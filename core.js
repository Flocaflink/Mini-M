/**
 * =========================================================================
 * Mini-M BabyStore Shared Core Engine (core.js)
 * Offline-First IndexedDB + Supabase Realtime/Delta + Google Sheets Backup
 * Used by both index.html (Desktop) and mobile.html (Mobile)
 * =========================================================================
 */
(function (global) {
  "use strict";

  const DB_NAME = "BabyStoreOwnerDB";
  const DB_VERSION = 5;

  const KEYS = {
    GAS_URL: "gas_endpoint_url",
    SB_URL: "babystore_supabase_url",
    SB_KEY: "babystore_supabase_key",
    SB_LAST_SYNC: "babystore_last_sb_sync",
    LAST_DAILY_BACKUP: "babystore_last_daily_backup_date",
    KNOWN_CLOUD_COUNTS: "babystore_known_cloud_counts"
  };

  const DEFAULT_SETTINGS = {
    RegularProfitMargin: 33,
    WholesaleProfitMargin: 15,
    DefaultYuanRate: 620,
    DefaultCargoFee: 2500,
    DefaultSupplierPct: 3,
    ProductTypes: ["Dress", "Pant", "Top", "T shirt", "Shirt", "Cap", "Set", "Boiler", "Romper", "Accessories"],
    ProductSizes: ["73", "80", "90", "100", "110", "120", "130", "140", "150"],
    ProductColors: ["ပန်း", "ဝါ", "ပြာ", "ခဲ", "ဖြူ", "နီ", "စိမ်း", "နက်", "လိမ္မော်", "ခရမ်း", "ကြား", "ပွင့်"],
    PaymentMethods: ["KPay", "WavePay", "COD", "AYA Pay"],
    DeliveryServices: ["Royal", "Wepots", "Ninja Van", "Safe", "self"],
    PaidStatuses: ["Paid", "Unpaid"],
    SupabaseUrl: "",
    SupabaseAnonKey: "",
    LastSheetsBackupDate: "",
    OriginalPriceBackups: {}
  };

  let db = null;
  let supabaseClient = null;
  let realtimeChannel = null;
  let isSyncingToSupabase = false;
  let heartbeatTimer = null;
  let listenersBound = false;

  let appSettings = { ...DEFAULT_SETTINGS };
  let isAutoBackupSkipped = false;
  let autoBackupSkipReason = "";

  let callbacks = {
    onProductsChange: () => {},
    onOrdersChange: () => {},
    onCustomersChange: () => {},
    onSettingsChange: () => {},
    onSyncStateChange: () => {}
  };

  // =========================================================================
  // UTILITY & BUSINESS MATH
  // =========================================================================
  function cleanRecordForSync(record) {
    if (!record || typeof record !== "object") return {};
    const copy = { ...record };
    delete copy._syncStatus;
    return copy;
  }

  function normalizePaidStatus(val) {
    if (val === undefined || val === null) return "";
    const s = String(val).trim();
    if (!s) return "";
    const lower = s.toLowerCase();
    if (lower === "paid") return "Paid";
    if (lower === "unpaid" || lower === "not received yet") return "Unpaid";
    return s;
  }

  function roundUpToThousand(num) {
    if (!num || num <= 0) return 0;
    return Math.ceil(num / 1000) * 1000;
  }

  function cleanColorCode(colorText) {
    const map = {
      "ပန်း": "PNK", "pink": "PNK",
      "ဝါ": "YEL", "yellow": "YEL",
      "ပြာ": "BLU", "blue": "BLU",
      "ခဲ": "GRY", "grey": "GRY", "gray": "GRY",
      "ဖြူ": "WHT", "white": "WHT",
      "နီ": "RED", "red": "RED",
      "စိမ်း": "GRN", "green": "GRN",
      "နက်": "BLK", "black": "BLK",
      "လိမ္မော်": "ORG", "orange": "ORG",
      "ခရမ်း": "PUR", "purple": "PUR",
      "ကြား": "STR", "striped": "STR",
      "ပွင့်": "FLR", "floral": "FLR"
    };
    const normalized = String(colorText || "").toLowerCase().trim();
    if (!normalized) return "DEF";
    if (map[normalized]) return map[normalized];

    // Deterministic FNV-1a 32-bit hash for collision-proof custom Burmese & English color codes
    let hash = 0x811c9dc5;
    for (let i = 0; i < normalized.length; i++) {
      hash ^= normalized.charCodeAt(i);
      hash = Math.imul(hash, 0x01000193);
    }
    const hex = (hash >>> 0).toString(16).toUpperCase().padStart(8, "0").slice(0, 4);
    const ascii = normalized.toUpperCase().replace(/[^A-Z0-9]/g, "").slice(0, 3);
    return ascii ? `${ascii}${hex}` : `C${hex}`;
  }

  function generateTimestampId(prefix) {
    const now = new Date();
    const yy = String(now.getFullYear()).slice(-2);
    const mm = String(now.getMonth() + 1).padStart(2, "0");
    const dd = String(now.getDate()).padStart(2, "0");
    const hh = String(now.getHours()).padStart(2, "0");
    const min = String(now.getMinutes()).padStart(2, "0");
    const ss = String(now.getSeconds()).padStart(2, "0");
    const rand = Math.floor(Math.random() * 90 + 10);
    return `${prefix}${yy}${mm}${dd}-${hh}${min}${ss}-${rand}`;
  }

  function generateNextSalesId() { return generateTimestampId("S"); }
  function generateNextItemCode() { return generateTimestampId("I"); }
  function generateNextCustomerId() { return generateTimestampId("C"); }

  function calculatePricing({ buyingYuan = 0, supplierPct = 0, yuanRate, cargoFee } = {}) {
    const y = parseFloat(buyingYuan) || 0;
    const sp = parseFloat(supplierPct) || 0;
    const rate = parseFloat(yuanRate) || Number(appSettings.DefaultYuanRate) || 620;
    const cargo = parseFloat(cargoFee) || Number(appSettings.DefaultCargoFee) || 2500;

    const totalCapital = Math.round(((y * (1 + sp / 100)) * rate) + cargo);
    const regMargin = Number(appSettings.RegularProfitMargin || 33) / 100;
    const wsMargin = Number(appSettings.WholesaleProfitMargin || 15) / 100;

    const normalPrice = Math.round(totalCapital * (1 + regMargin));
    const sellingPriceSuggested = roundUpToThousand(normalPrice);
    const wholesaleSuggested = roundUpToThousand(totalCapital * (1 + wsMargin));

    return { totalCapital, normalPrice, sellingPriceSuggested, wholesaleSuggested };
  }

  function calculateDiscount({ subtotal = 0, type = "none", value = 0, cashback = 0, threshold = 100000 } = {}) {
    const sub = Math.max(0, Number(subtotal) || 0);
    let discountAmount = 0;
    let label = "Discount:";

    if (type === "percentage") {
      const pct = parseFloat(value) || 0;
      discountAmount = Math.round(sub * (pct / 100));
      label = `Discount (${pct}%):`;
    } else if (type === "flat") {
      const flat = parseFloat(value) || 0;
      discountAmount = Math.min(sub, flat);
      label = "Flat Discount:";
    } else if (type === "tiered") {
      const cb = parseFloat(cashback) || 0;
      const th = parseFloat(threshold) || 100000;
      if (th > 0 && sub >= th) {
        const tiers = Math.floor(sub / th);
        discountAmount = tiers * cb;
        label = `Cashback (${tiers}x Tier):`;
      }
    }

    discountAmount = Math.min(sub, Math.max(0, discountAmount));
    const netTotal = Math.max(0, sub - discountAmount);
    return { type, discountAmount, netTotal, label };
  }

  function computeCustomerStats(customerId, orders) {
    const valid = (orders || []).filter(o => o.CustomerID === customerId && o.Status !== "Cancelled");
    valid.sort((a, b) => new Date(b.Date) - new Date(a.Date));
    const totalSpend = valid.reduce((sum, o) => sum + (Number(o.TotalAmount) || 0), 0);
    return {
      orderCount: valid.length,
      totalSpend,
      lastOrder: valid[0] || null,
      lastOrderDate: valid[0] ? valid[0].Date : null
    };
  }

  function computeAnalytics(orders, products, { period = "today", startDate = "", endDate = "" } = {}) {
    const now = new Date();
    const todayStr = now.toISOString().slice(0, 10);

    const validOrders = (orders || []).filter(o => {
      if (o.Status === "Cancelled") return false;
      const orderDate = new Date(o.Date);
      const orderDateStr = orderDate.toISOString().slice(0, 10);
      if (period === "today") return orderDateStr === todayStr;
      if (period === "this_month") return orderDate.getFullYear() === now.getFullYear() && orderDate.getMonth() === now.getMonth();
      if (period === "last_30") {
        const cutoff = new Date();
        cutoff.setDate(now.getDate() - 30);
        return orderDate >= cutoff;
      }
      if (period === "custom") {
        if (startDate && orderDateStr < startDate) return false;
        if (endDate && orderDateStr > endDate) return false;
        return true;
      }
      return true;
    });

    let totalRevenue = 0;
    let totalItemsSold = 0;
    let totalEstimatedCost = 0;

    const prodMap = new Map((products || []).map(p => [p.ProductID, p]));
    const categoryCountMap = new Map();
    const sizeCountMap = new Map();
    const paymentCountMap = new Map();
    const variantSalesMap = new Map();

    validOrders.forEach(o => {
      totalRevenue += Number(o.TotalAmount) || 0;
      const pType = o.PaymentType || "Other";
      paymentCountMap.set(pType, (paymentCountMap.get(pType) || 0) + (Number(o.TotalAmount) || 0));

      const items = Array.isArray(o.ItemList) ? o.ItemList : [];
      items.forEach(i => {
        const qty = Number(i.Quantity) || 0;
        totalItemsSold += qty;

        const prod = prodMap.get(i.ProductID);
        totalEstimatedCost += qty * (prod ? (Number(prod.TotalCapital) || 0) : 0);

        const cat = (prod && prod.Type) ? prod.Type : "Other";
        categoryCountMap.set(cat, (categoryCountMap.get(cat) || 0) + qty);

        const sz = i.Size || "Other";
        sizeCountMap.set(sz, (sizeCountMap.get(sz) || 0) + qty);

        const vKey = i.ProductID;
        const existing = variantSalesMap.get(vKey) || { name: i.Name_MM, size: i.Size, color: i.ColorPattern, qty: 0, revenue: 0 };
        existing.qty += qty;
        existing.revenue += Number(i.Subtotal) || 0;
        variantSalesMap.set(vKey, existing);
      });
    });

    const grossProfit = Math.max(0, totalRevenue - totalEstimatedCost);
    const profitMargin = totalRevenue > 0 ? Math.round((grossProfit / totalRevenue) * 100) : 0;
    const avgOrderValue = validOrders.length > 0 ? Math.round(totalRevenue / validOrders.length) : 0;

    let shelfValuation = 0;
    let totalShelfUnits = 0;
    (products || []).forEach(p => {
      const stock = Number(p.Stock) || 0;
      shelfValuation += stock * (Number(p.TotalCapital) || 0);
      totalShelfUnits += stock;
    });

    const topVariants = [...variantSalesMap.values()].sort((a, b) => b.qty - a.qty).slice(0, 5);

    return {
      orderCount: validOrders.length,
      totalRevenue,
      grossProfit,
      profitMargin,
      totalItemsSold,
      avgOrderValue,
      shelfValuation,
      totalShelfUnits,
      categoryCountMap,
      sizeCountMap,
      paymentCountMap,
      topVariants
    };
  }

  // =========================================================================
  // INDEXEDDB CORE
  // =========================================================================
  function initDatabase() {
    return new Promise((resolve, reject) => {
      const request = indexedDB.open(DB_NAME, DB_VERSION);

      request.onupgradeneeded = (e) => {
        const d = e.target.result;
        if (!d.objectStoreNames.contains("products")) {
          const pStore = d.createObjectStore("products", { keyPath: "ProductID" });
          pStore.createIndex("ItemCode", "ItemCode", { unique: false });
          pStore.createIndex("Type", "Type", { unique: false });
          pStore.createIndex("Sex", "Sex", { unique: false });
          pStore.createIndex("Size", "Size", { unique: false });
        }
        if (!d.objectStoreNames.contains("orders")) {
          const oStore = d.createObjectStore("orders", { keyPath: "SalesID" });
          oStore.createIndex("CustomerID", "CustomerID", { unique: false });
          oStore.createIndex("Phone", "Phone", { unique: false });
          oStore.createIndex("Status", "Status", { unique: false });
        }
        if (!d.objectStoreNames.contains("customers")) {
          const cStore = d.createObjectStore("customers", { keyPath: "CustomerID" });
          cStore.createIndex("FullName", "FullName", { unique: false });
          cStore.createIndex("Phone", "Phone", { unique: false });
        }
        if (!d.objectStoreNames.contains("settings")) {
          d.createObjectStore("settings", { keyPath: "key" });
        }
      };

      request.onsuccess = (e) => {
        db = e.target.result;
        resolve(db);
      };
      request.onerror = (e) => reject(new Error("IndexedDB Error: " + e.target.error));
    });
  }

  function dbGetAll(storeName) {
    return new Promise((resolve) => {
      if (!db) return resolve([]);
      const tx = db.transaction(storeName, "readonly");
      tx.objectStore(storeName).getAll().onsuccess = (e) => resolve(e.target.result || []);
    });
  }

  function dbGet(storeName, key) {
    return new Promise((resolve) => {
      if (!db || key === undefined || key === null || key === "") return resolve(null);
      const tx = db.transaction(storeName, "readonly");
      const req = tx.objectStore(storeName).get(key);
      req.onsuccess = (e) => resolve(e.target.result || null);
      req.onerror = () => resolve(null);
    });
  }

  function dbPut(storeName, record) {
    return new Promise((resolve, reject) => {
      if (!db) return reject(new Error("Database not initialized"));
      const tx = db.transaction(storeName, "readwrite");
      tx.objectStore(storeName).put(record).onsuccess = () => {
        emitSyncState();
        resolve(true);
      };
      tx.onerror = (e) => reject(e.target.error);
    });
  }

  function getDb() { return db; }
  function getSettings() { return appSettings; }

  async function loadLocalSettings() {
    try {
      const saved = await dbGetAll("settings");
      if (saved && saved.length > 0) {
        saved.forEach(row => {
          appSettings[row.key] = row.value;
        });
      }
      if (!Array.isArray(appSettings.PaidStatuses) || appSettings.PaidStatuses.length === 0) {
        appSettings.PaidStatuses = ["Paid", "Unpaid"];
      } else {
        appSettings.PaidStatuses = [...new Set(appSettings.PaidStatuses.map(normalizePaidStatus).filter(Boolean))];
        if (!appSettings.PaidStatuses.includes("Paid")) appSettings.PaidStatuses.unshift("Paid");
        if (!appSettings.PaidStatuses.includes("Unpaid")) appSettings.PaidStatuses.push("Unpaid");
      }
    } catch (e) {
      console.warn("Using fallback settings:", e);
    }
    callbacks.onSettingsChange(appSettings);
    return appSettings;
  }

  async function persistUpdatedSettings(newRates = {}, { pushNow = true } = {}) {
    let hasChanges = false;
    for (const [k, v] of Object.entries(newRates)) {
      if (v !== undefined && v !== null && JSON.stringify(appSettings[k]) !== JSON.stringify(v)) {
        appSettings[k] = v;
        hasChanges = true;
      }
    }

    if (hasChanges && db) {
      const tx = db.transaction("settings", "readwrite");
      const store = tx.objectStore("settings");
      for (const [k, v] of Object.entries(appSettings)) {
        store.put({ key: k, value: v, _syncStatus: "pending_upload" });
      }
      await new Promise(r => { tx.oncomplete = r; });
      callbacks.onSettingsChange(appSettings);
      await emitSyncState();
      if (pushNow) pushSettingsToSupabase();
    }
  }

  async function getUnsavedCounts() {
    const [products, orders, customers, settings] = await Promise.all([
      dbGetAll("products"),
      dbGetAll("orders"),
      dbGetAll("customers"),
      dbGetAll("settings")
    ]);
    const unsavedProds = products.filter(p => p._syncStatus === "pending_upload").length;
    const unsavedOrders = orders.filter(o => o._syncStatus === "pending_upload").length;
    const unsavedCusts = customers.filter(c => c._syncStatus === "pending_upload").length;
    const unsavedSettings = settings.filter(s => s._syncStatus === "pending_upload").length > 0 ? 1 : 0;
    return {
      products: unsavedProds,
      orders: unsavedOrders,
      customers: unsavedCusts,
      settings: unsavedSettings,
      total: unsavedProds + unsavedOrders + unsavedCusts + unsavedSettings
    };
  }

  async function emitSyncState(override = {}) {
    const counts = db ? await getUnsavedCounts() : { products: 0, orders: 0, customers: 0, settings: 0, total: 0 };
    const sbUrl = (localStorage.getItem(KEYS.SB_URL) || "").trim();
    const sbKey = (localStorage.getItem(KEYS.SB_KEY) || "").trim();

    let supabaseState = "not_configured";
    if (override.supabaseState) {
      supabaseState = override.supabaseState;
    } else if (!sbUrl || !sbKey) {
      supabaseState = "not_configured";
    } else if (!navigator.onLine) {
      supabaseState = "offline";
    } else if (supabaseClient) {
      supabaseState = "online";
    } else {
      supabaseState = "error";
    }

    callbacks.onSyncStateChange({
      supabaseState,
      unsaved: counts,
      isAutoBackupSkipped,
      autoBackupSkipReason
    });
  }

  // =========================================================================
  // MAPPERS (Supabase snake_case <-> IndexedDB PascalCase)
  // =========================================================================
  function mapProductFromSb(p) {
    return {
      ProductID: p.product_id,
      ItemCode: p.item_code || "",
      Name_MM: p.name_mm,
      Sex: p.sex || "Unisex",
      Type: p.type || "",
      Length: p.length || "တို",
      Size: p.size,
      ColorPattern: p.color_pattern || "",
      Remark: p.remark || "",
      Stock: Number(p.stock) || 0,
      BuyingYuan: Number(p.buying_yuan) || 0,
      SupplierPct: Number(p.supplier_pct) || 0,
      YuanRate: Number(p.yuan_rate) || 620,
      CargoFee: Number(p.cargo_fee) || 2500,
      TotalCapital: Number(p.total_capital) || 0,
      NormalPrice: Number(p.normal_price) || 0,
      SellingPrice: Number(p.selling_price) || 0,
      WholesalePrice: Number(p.wholesale_price) || 0,
      LastModified: p.last_modified || new Date().toISOString(),
      _syncStatus: "synced"
    };
  }

  function mapProductToSb(p) {
    return {
      product_id: p.ProductID,
      item_code: p.ItemCode || "",
      name_mm: p.Name_MM,
      sex: p.Sex || "Unisex",
      type: p.Type || "",
      length: p.Length || "တို",
      size: String(p.Size || ""),
      color_pattern: p.ColorPattern || "",
      remark: p.Remark || "",
      stock: Number(p.Stock) || 0,
      buying_yuan: Number(p.BuyingYuan) || 0,
      supplier_pct: Number(p.SupplierPct) || 0,
      yuan_rate: Number(p.YuanRate) || 620,
      cargo_fee: Number(p.CargoFee) || 2500,
      total_capital: Number(p.TotalCapital) || 0,
      normal_price: Number(p.NormalPrice) || 0,
      selling_price: Number(p.SellingPrice) || 0,
      wholesale_price: Number(p.WholesalePrice) || 0,
      last_modified: p.LastModified || new Date().toISOString()
    };
  }

  function mapOrderFromSb(o) {
    let items = o.item_list;
    if (typeof items === "string") {
      try { items = JSON.parse(items); } catch (e) { items = []; }
    }
    return {
      SalesID: o.sales_id,
      Date: o.date,
      CustomerID: o.customer_id || "",
      CustomerName: o.customer_name || "",
      Phone: o.phone || "",
      DeliveryName: o.delivery_name || "",
      DeliveryAddress: o.delivery_address || "",
      TownshipCity: o.township_city || "",
      ItemList: Array.isArray(items) ? items : [],
      Subtotal: Number(o.subtotal) || 0,
      DiscountType: o.discount_type || "none",
      DiscountAmount: Number(o.discount_amount) || 0,
      DiscountLabel: o.discount_label || "",
      TotalAmount: Number(o.total_amount) || 0,
      PaymentType: o.payment_type || "",
      PaidStatus: normalizePaidStatus(o.paid_status),
      Status: o.status || "Confirmed",
      Remark: o.remark || "",
      LastModified: o.last_modified || new Date().toISOString(),
      _syncStatus: "synced"
    };
  }

  function mapOrderToSb(o) {
    let items = o.ItemList;
    if (typeof items === "string") {
      try { items = JSON.parse(items); } catch (e) { items = []; }
    }
    return {
      sales_id: o.SalesID,
      date: o.Date,
      customer_id: o.CustomerID || "",
      customer_name: o.CustomerName || "Unknown",
      phone: o.Phone || "",
      delivery_name: o.DeliveryName || "",
      delivery_address: o.DeliveryAddress || "",
      township_city: o.TownshipCity || "",
      item_list: Array.isArray(items) ? items : [],
      subtotal: Number(o.Subtotal) || 0,
      discount_type: o.DiscountType || "none",
      discount_amount: Number(o.DiscountAmount) || 0,
      discount_label: o.DiscountLabel || "",
      total_amount: Number(o.TotalAmount) || 0,
      payment_type: o.PaymentType || "",
      paid_status: normalizePaidStatus(o.PaidStatus) || "Unpaid",
      status: o.Status || "Confirmed",
      remark: o.Remark || "",
      last_modified: o.LastModified || new Date().toISOString()
    };
  }

  function mapCustomerFromSb(c) {
    return {
      CustomerID: c.customer_id,
      FullName: c.full_name || "",
      Phone: c.phone || "",
      DefaultAddress: c.default_address || "",
      TownshipCity: c.township_city || "",
      Remark: c.remark || "",
      TotalSpend: Number(c.total_spend) || 0,
      LastOrderDate: c.last_order_date || new Date().toISOString(),
      _syncStatus: "synced"
    };
  }

  function mapCustomerToSb(c) {
    return {
      customer_id: c.CustomerID,
      full_name: c.FullName || "",
      phone: c.Phone || "",
      default_address: c.DefaultAddress || "",
      township_city: c.TownshipCity || "",
      remark: c.Remark || "",
      total_spend: Number(c.TotalSpend) || 0,
      last_order_date: c.LastOrderDate || new Date().toISOString()
    };
  }

  // =========================================================================
  // SAFE MERGE & SYNC FLAGS
  // =========================================================================
  async function smartMergeCollection(storeName, keyField, cloudItems) {
    const localItems = await dbGetAll(storeName);
    const localMap = new Map(localItems.map(item => [item[keyField], item]));

    const tx = db.transaction(storeName, "readwrite");
    const store = tx.objectStore(storeName);

    for (const cloudItem of cloudItems) {
      const key = cloudItem[keyField];
      const local = localMap.get(key);
      if (!local || local._syncStatus !== "pending_upload") {
        cloudItem._syncStatus = "synced";
        store.put(cloudItem);
      }
    }

    return new Promise((resolve, reject) => {
      tx.oncomplete = () => resolve(true);
      tx.onerror = () => reject(tx.error);
    });
  }

  async function markAllAsSynced(storeName, items) {
    const keyField = storeName === "products" ? "ProductID" : (storeName === "orders" ? "SalesID" : "CustomerID");
    const tx = db.transaction(storeName, "readwrite");
    const store = tx.objectStore(storeName);

    for (const item of items) {
      const req = store.get(item[keyField]);
      req.onsuccess = () => {
        const current = req.result;
        if (current && current.LastModified === item.LastModified) {
          current._syncStatus = "synced";
          store.put(current);
        }
      };
    }

    return new Promise(resolve => { tx.oncomplete = () => resolve(true); });
  }

  // =========================================================================
  // SUPABASE CLIENT, REALTIME & DELTA SYNC
  // =========================================================================
  function cleanCredential(raw) {
    return (raw || "").trim().replace(/^["']|["']$/g, "").trim();
  }

  function initSupabaseClient() {
    const sbUrl = cleanCredential(localStorage.getItem(KEYS.SB_URL) || appSettings.SupabaseUrl);
    const sbKey = cleanCredential(localStorage.getItem(KEYS.SB_KEY) || appSettings.SupabaseAnonKey);

    if (!sbUrl || !sbKey || typeof global.supabase === "undefined") {
      supabaseClient = null;
      emitSyncState();
      return null;
    }

    try {
      if (realtimeChannel && supabaseClient) {
        try { supabaseClient.removeChannel(realtimeChannel); } catch (e) {}
        realtimeChannel = null;
      }

      supabaseClient = global.supabase.createClient(sbUrl, sbKey, {
        auth: { persistSession: false, autoRefreshToken: false, detectSessionInUrl: false },
        global: { headers: { apikey: sbKey, Authorization: `Bearer ${sbKey}` } }
      });

      setupSupabaseRealtime();
      pullSupabaseDeltas(false);
      pushPendingToSupabase();
      bindLifecycleListeners();
      emitSyncState({ supabaseState: navigator.onLine ? "online" : "offline" });
      return supabaseClient;
    } catch (err) {
      console.error("Supabase init error:", err);
      supabaseClient = null;
      emitSyncState({ supabaseState: "error" });
      return null;
    }
  }

  function bindLifecycleListeners() {
    if (listenersBound) return;
    listenersBound = true;

    global.addEventListener("online", () => {
      emitSyncState({ supabaseState: "online" });
      pushPendingToSupabase();
      pullSupabaseDeltas(false);
    });
    global.addEventListener("offline", () => {
      emitSyncState({ supabaseState: "offline" });
    });
    global.addEventListener("focus", () => {
      if (navigator.onLine && supabaseClient) pullSupabaseDeltas(false);
    });
    document.addEventListener("visibilitychange", () => {
      if (document.visibilityState === "visible" && navigator.onLine && supabaseClient) {
        pullSupabaseDeltas(false);
      }
    });

    if (!heartbeatTimer) {
      heartbeatTimer = setInterval(async () => {
        if (navigator.onLine && supabaseClient) {
          await pushPendingToSupabase();
          await pullSupabaseDeltas(false);
        }
      }, 300000);
    }
  }

  function setupSupabaseRealtime() {
    if (!supabaseClient) return;

    realtimeChannel = supabaseClient
      .channel("babystore-shared-realtime")
      .on("postgres_changes", { event: "*", schema: "public", table: "products" }, payload => {
        if (!payload.new || !db) return;
        const tx = db.transaction("products", "readwrite");
        const store = tx.objectStore("products");
        const req = store.get(payload.new.product_id);
        req.onsuccess = () => {
          const local = req.result;
          if (local && local._syncStatus === "pending_upload") return;
          store.put(mapProductFromSb(payload.new));
        };
        tx.oncomplete = () => { callbacks.onProductsChange(); };
      })
      .on("postgres_changes", { event: "*", schema: "public", table: "orders" }, payload => {
        if (!payload.new || !db) return;
        const tx = db.transaction("orders", "readwrite");
        const store = tx.objectStore("orders");
        const req = store.get(payload.new.sales_id);
        req.onsuccess = () => {
          const local = req.result;
          if (local && local._syncStatus === "pending_upload") return;
          store.put(mapOrderFromSb(payload.new));
        };
        tx.oncomplete = () => { callbacks.onOrdersChange(); };
      })
      .on("postgres_changes", { event: "*", schema: "public", table: "customers" }, payload => {
        if (!db) return;
        if (payload.eventType === "DELETE" && payload.old && payload.old.customer_id) {
          const txDel = db.transaction("customers", "readwrite");
          txDel.objectStore("customers").delete(payload.old.customer_id);
          txDel.oncomplete = () => { callbacks.onCustomersChange(); };
          return;
        }
        if (!payload.new || !payload.new.customer_id) return;
        const tx = db.transaction("customers", "readwrite");
        const store = tx.objectStore("customers");
        const req = store.get(payload.new.customer_id);
        req.onsuccess = () => {
          const local = req.result;
          if (local && local._syncStatus === "pending_upload") return;
          store.put(mapCustomerFromSb(payload.new));
        };
        tx.oncomplete = () => { callbacks.onCustomersChange(); };
      })
      .on("postgres_changes", { event: "*", schema: "public", table: "store_settings" }, payload => {
        if (!payload.new || !db) return;
        const { key, value } = payload.new;
        appSettings[key] = value;
        const tx = db.transaction("settings", "readwrite");
        tx.objectStore("settings").put({ key, value, _syncStatus: "synced" });
        tx.oncomplete = () => {
          if (key === "LastSheetsBackupDate" && value) {
            localStorage.setItem(KEYS.LAST_DAILY_BACKUP, String(value));
          }
          callbacks.onSettingsChange(appSettings);
        };
      })
      .subscribe();
  }

  async function testSupabaseConnection(url, key) {
    const u = cleanCredential(url || localStorage.getItem(KEYS.SB_URL));
    const k = cleanCredential(key || localStorage.getItem(KEYS.SB_KEY));
    if (!u || !k) throw new Error("Please enter both Supabase URL and Key.");
    const client = global.supabase.createClient(u, k);
    const { error } = await client.from("products").select("product_id").limit(1);
    if (error) throw error;
    return true;
  }

  async function pushPendingToSupabase() {
    if (!supabaseClient || !db || isSyncingToSupabase || !navigator.onLine) return;
    isSyncingToSupabase = true;

    try {
      const [products, orders, customers, settingsRows] = await Promise.all([
        dbGetAll("products"),
        dbGetAll("orders"),
        dbGetAll("customers"),
        dbGetAll("settings")
      ]);

      const CHUNK_SIZE = 200;
      const unsavedProds = products.filter(p => p._syncStatus === "pending_upload");
      const unsavedOrders = orders.filter(o => o._syncStatus === "pending_upload");
      const unsavedCusts = customers.filter(c => c._syncStatus === "pending_upload");
      const hasUnsavedSettings = settingsRows.some(s => s._syncStatus === "pending_upload");

      for (let i = 0; i < unsavedProds.length; i += CHUNK_SIZE) {
        const chunk = unsavedProds.slice(i, i + CHUNK_SIZE);
        const { error } = await supabaseClient.from("products").upsert(chunk.map(mapProductToSb));
        if (error) { console.warn("Products chunk push error:", error); break; }
        await markAllAsSynced("products", chunk);
      }

      for (let i = 0; i < unsavedOrders.length; i += CHUNK_SIZE) {
        const chunk = unsavedOrders.slice(i, i + CHUNK_SIZE);
        const { error } = await supabaseClient.from("orders").upsert(chunk.map(mapOrderToSb));
        if (error) { console.warn("Orders chunk push error:", error); break; }
        await markAllAsSynced("orders", chunk);
      }

      for (let i = 0; i < unsavedCusts.length; i += CHUNK_SIZE) {
        const chunk = unsavedCusts.slice(i, i + CHUNK_SIZE);
        const payload = chunk.map(c => {
          const stats = computeCustomerStats(c.CustomerID, orders);
          return mapCustomerToSb({ ...c, TotalSpend: stats.totalSpend });
        });
        const { error } = await supabaseClient.from("customers").upsert(payload);
        if (error) { console.warn("Customers chunk push error:", error); break; }
        await markAllAsSynced("customers", chunk);
      }

      if (hasUnsavedSettings) {
        await pushSettingsToSupabase();
      }

      await emitSyncState();
    } catch (err) {
      console.warn("Supabase outbound push paused:", err);
    } finally {
      isSyncingToSupabase = false;
      const [pLeft, oLeft, cLeft] = await Promise.all([
        dbGetAll("products"), dbGetAll("orders"), dbGetAll("customers")
      ]);
      if (
        navigator.onLine &&
        (pLeft.some(x => x._syncStatus === "pending_upload") ||
         oLeft.some(x => x._syncStatus === "pending_upload") ||
         cLeft.some(x => x._syncStatus === "pending_upload"))
      ) {
        setTimeout(pushPendingToSupabase, 250);
      }
    }
  }

  async function pushSettingsToSupabase() {
    if (!supabaseClient || !navigator.onLine) return;
    try {
      const payload = Object.entries(appSettings).map(([k, v]) => ({
        key: k,
        value: v,
        updated_at: new Date().toISOString()
      }));
      const { error } = await supabaseClient.from("store_settings").upsert(payload);
      if (!error && db) {
        const tx = db.transaction("settings", "readwrite");
        const store = tx.objectStore("settings");
        for (const [k, v] of Object.entries(appSettings)) {
          store.put({ key: k, value: v, _syncStatus: "synced" });
        }
        await new Promise(r => { tx.oncomplete = r; });
        await emitSyncState();
      }
    } catch (err) {
      console.warn("Could not push settings to Supabase:", err);
    }
  }

  async function pullSupabaseDeltas(userInitiated = false) {
    if (!supabaseClient || !db || !navigator.onLine) return { products: 0, orders: 0, customers: 0, settings: 0 };

    const lastSync = localStorage.getItem(KEYS.SB_LAST_SYNC) || "1970-01-01T00:00:00Z";
    const [pRes, oRes, cRes, sRes] = await Promise.all([
      supabaseClient.from("products").select("*").gt("updated_at", lastSync),
      supabaseClient.from("orders").select("*").gt("updated_at", lastSync),
      supabaseClient.from("customers").select("*").gt("updated_at", lastSync),
      supabaseClient.from("store_settings").select("*").gt("updated_at", lastSync)
    ]);

    let changedP = false, changedO = false, changedC = false, changedS = false;

    if (!pRes.error && pRes.data && pRes.data.length > 0) {
      await smartMergeCollection("products", "ProductID", pRes.data.map(mapProductFromSb));
      changedP = true;
    }
    if (!oRes.error && oRes.data && oRes.data.length > 0) {
      await smartMergeCollection("orders", "SalesID", oRes.data.map(mapOrderFromSb));
      changedO = true;
    }
    if (!cRes.error && cRes.data && cRes.data.length > 0) {
      await smartMergeCollection("customers", "CustomerID", cRes.data.map(mapCustomerFromSb));
      changedC = true;
    }
    if (!sRes.error && sRes.data && sRes.data.length > 0) {
      const tx = db.transaction("settings", "readwrite");
      const store = tx.objectStore("settings");
      sRes.data.forEach(row => {
        appSettings[row.key] = row.value;
        store.put({ key: row.key, value: row.value, _syncStatus: "synced" });
        if (row.key === "LastSheetsBackupDate" && row.value) {
          localStorage.setItem(KEYS.LAST_DAILY_BACKUP, String(row.value));
        }
      });
      await new Promise(r => { tx.oncomplete = r; });
      changedS = true;
    }

    localStorage.setItem(KEYS.SB_LAST_SYNC, new Date().toISOString());

    if (changedP) callbacks.onProductsChange();
    if (changedO) callbacks.onOrdersChange();
    if (changedC) callbacks.onCustomersChange();
    if (changedS) callbacks.onSettingsChange(appSettings);
    await emitSyncState();

    return {
      products: pRes.data ? pRes.data.length : 0,
      orders: oRes.data ? oRes.data.length : 0,
      customers: cRes.data ? cRes.data.length : 0,
      settings: sRes.data ? sRes.data.length : 0
    };
  }

  async function fetchFullTablePaged(tableName) {
    const PAGE_SIZE = 1000;
    let allRows = [];
    let from = 0;
    while (true) {
      const { data, error } = await supabaseClient.from(tableName).select("*").range(from, from + PAGE_SIZE - 1);
      if (error) throw new Error(`${tableName} fetch error: ${error.message}`);
      if (!data || data.length === 0) break;
      allRows = allRows.concat(data);
      if (data.length < PAGE_SIZE) break;
      from += PAGE_SIZE;
    }
    return allRows;
  }

  // Pending-safe full hydration (never wipes unsaved offline edits!)
  async function forceFullSupabaseHydration() {
    if (!supabaseClient || !navigator.onLine) throw new Error("Supabase is offline. Check settings.");

    const [pData, oData, cData, sData] = await Promise.all([
      fetchFullTablePaged("products"),
      fetchFullTablePaged("orders"),
      fetchFullTablePaged("customers"),
      fetchFullTablePaged("store_settings")
    ]);

    if (sData.length > 0) {
      const txS = db.transaction("settings", "readwrite");
      const storeS = txS.objectStore("settings");
      sData.forEach(r => {
        appSettings[r.key] = r.value;
        storeS.put({ key: r.key, value: r.value, _syncStatus: "synced" });
        if (r.key === "LastSheetsBackupDate" && r.value) {
          localStorage.setItem(KEYS.LAST_DAILY_BACKUP, String(r.value));
        }
      });
      await new Promise(r => { txS.oncomplete = r; });
    }
    if (pData.length > 0) await smartMergeCollection("products", "ProductID", pData.map(mapProductFromSb));
    if (oData.length > 0) await smartMergeCollection("orders", "SalesID", oData.map(mapOrderFromSb));
    if (cData.length > 0) await smartMergeCollection("customers", "CustomerID", cData.map(mapCustomerFromSb));

    localStorage.setItem(KEYS.SB_LAST_SYNC, new Date().toISOString());

    callbacks.onSettingsChange(appSettings);
    callbacks.onProductsChange();
    callbacks.onOrdersChange();
    callbacks.onCustomersChange();
    await emitSyncState();

    return { products: pData.length, orders: oData.length, customers: cData.length, settings: sData.length };
  }

  async function migrateLocalMasterToSupabase(onProgress = () => {}) {
    if (!supabaseClient || !navigator.onLine) throw new Error("Supabase client is not connected or device is offline.");

    const [products, orders, customers] = await Promise.all([
      dbGetAll("products"),
      dbGetAll("orders"),
      dbGetAll("customers")
    ]);

    const settingsEntries = Object.entries(appSettings);
    const total = products.length + orders.length + customers.length + settingsEntries.length;
    if (total === 0) throw new Error("Local database is empty. Download from Sheets first.");

    let done = 0;
    const BATCH_SIZE = 50;

    onProgress(done, total, "1/4 Syncing Store Settings...");
    const { error: sErr } = await supabaseClient.from("store_settings").upsert(
      settingsEntries.map(([k, v]) => ({ key: k, value: v, updated_at: new Date().toISOString() }))
    );
    if (sErr) throw new Error("Settings migration failed: " + sErr.message);
    done += settingsEntries.length;

    for (let i = 0; i < products.length; i += BATCH_SIZE) {
      const chunk = products.slice(i, i + BATCH_SIZE);
      const { error } = await supabaseClient.from("products").upsert(chunk.map(mapProductToSb));
      if (error) throw new Error("Products batch failed: " + error.message);
      done += chunk.length;
      onProgress(done, total, "2/4 Syncing Products...");
    }

    for (let i = 0; i < customers.length; i += BATCH_SIZE) {
      const chunk = customers.slice(i, i + BATCH_SIZE);
      const payload = chunk.map(c => {
        const stats = computeCustomerStats(c.CustomerID, orders);
        return mapCustomerToSb({ ...c, TotalSpend: stats.totalSpend });
      });
      const { error } = await supabaseClient.from("customers").upsert(payload);
      if (error) throw new Error("Customers batch failed: " + error.message);
      done += chunk.length;
      onProgress(done, total, "3/4 Syncing Customers...");
    }

    for (let i = 0; i < orders.length; i += BATCH_SIZE) {
      const chunk = orders.slice(i, i + BATCH_SIZE);
      const { error } = await supabaseClient.from("orders").upsert(chunk.map(mapOrderToSb));
      if (error) throw new Error("Orders batch failed: " + error.message);
      done += chunk.length;
      onProgress(done, total, "4/4 Syncing Orders...");
    }

    await Promise.all([
      markAllAsSynced("products", products),
      markAllAsSynced("orders", orders),
      markAllAsSynced("customers", customers)
    ]);

    const sTx = db.transaction("settings", "readwrite");
    const sStore = sTx.objectStore("settings");
    for (const [k, v] of Object.entries(appSettings)) {
      sStore.put({ key: k, value: v, _syncStatus: "synced" });
    }
    await new Promise(r => { sTx.oncomplete = r; });

    localStorage.setItem(KEYS.SB_LAST_SYNC, new Date().toISOString());
    await emitSyncState();
    onProgress(total, total, "Completed");
    return { products: products.length, orders: orders.length, customers: customers.length };
  }

  // =========================================================================
  // GOOGLE APPS SCRIPT / SHEETS COLD BACKUP
  // =========================================================================
  function getGasEndpointUrl() {
    return (localStorage.getItem(KEYS.GAS_URL) || "").trim();
  }

  async function testGasEndpointConnection(url) {
    const target = (url || getGasEndpointUrl()).trim();
    if (!target) throw new Error("Please enter a Google Apps Script Web App URL first.");
    const res = await fetch(target);
    const data = await res.json();
    if (data.status !== "success") throw new Error(data.message || "Unexpected response from Apps Script.");
    return data;
  }

  async function downloadFromGoogleSheets() {
    const gasUrl = getGasEndpointUrl();
    if (!gasUrl) throw new Error("MISSING_GAS_URL");

    const response = await fetch(gasUrl, { method: "GET" });
    const res = await response.json();
    if (res.status !== "success") throw new Error(res.message || "Failed to pull data from Google Sheets.");

    const { products = [], orders = [], customers = [], settings = {} } = res.data || {};

    await smartMergeCollection("products", "ProductID", products);

    localStorage.setItem(KEYS.KNOWN_CLOUD_COUNTS, JSON.stringify({
      products: products.length,
      orders: orders.length,
      customers: customers.length
    }));

    const normalizedOrders = orders.map(o => {
      let items = o.ItemList;
      if (typeof items === "string") {
        try { items = JSON.parse(items); } catch (e) { items = []; }
      }
      return { ...o, ItemList: Array.isArray(items) ? items : [], PaidStatus: normalizePaidStatus(o.PaidStatus) };
    });
    await smartMergeCollection("orders", "SalesID", normalizedOrders);

    let legacyCounter = 1;
    const normalizedCustomers = customers.map(c => ({
      ...c,
      CustomerID: c.CustomerID || ("C" + String(legacyCounter++).padStart(6, "0")),
      FullName: c.FullName || "Customer",
      Phone: c.Phone ? String(c.Phone).trim() : "",
      DefaultAddress: c.DefaultAddress || "",
      TownshipCity: c.TownshipCity || "",
      Remark: c.Remark || "",
      LastOrderDate: c.LastOrderDate || new Date().toISOString()
    }));
    await smartMergeCollection("customers", "CustomerID", normalizedCustomers);

    if (settings && typeof settings === "object") {
      const tx = db.transaction("settings", "readwrite");
      const sStore = tx.objectStore("settings");
      Object.keys(settings).forEach(k => {
        if (k === "OriginalPriceBackups" && (typeof settings[k] !== "object" || settings[k] === null || Array.isArray(settings[k]))) {
          return;
        }
        appSettings[k] = settings[k];
        sStore.put({ key: k, value: settings[k], _syncStatus: "synced" });
      });
      await new Promise(r => { tx.oncomplete = r; });
      if (settings.LastSheetsBackupDate) {
        localStorage.setItem(KEYS.LAST_DAILY_BACKUP, String(settings.LastSheetsBackupDate));
      }
    }

    callbacks.onSettingsChange(appSettings);
    callbacks.onProductsChange();
    callbacks.onOrdersChange();
    callbacks.onCustomersChange();
    await emitSyncState();
    return { products: products.length, orders: orders.length, customers: customers.length };
  }

  async function uploadToGoogleSheets() {
    const gasUrl = getGasEndpointUrl();
    if (!gasUrl) throw new Error("MISSING_GAS_URL");

    const [products, orders, customers] = await Promise.all([
      dbGetAll("products"),
      dbGetAll("orders"),
      dbGetAll("customers")
    ]);

    const todayStr = new Date().toISOString().slice(0, 10);
    const settingsToBackup = { ...appSettings, LastSheetsBackupDate: todayStr };
    // Exclude OriginalPriceBackups from Sheets (stored safely as JSONB in Supabase; would exceed Sheets 50k char cell limit)
    delete settingsToBackup.OriginalPriceBackups;

    const payload = {
      products: products.map(cleanRecordForSync),
      orders: orders.map(o => cleanRecordForSync({ ...o, PaidStatus: normalizePaidStatus(o.PaidStatus) })),
      customers: customers.map(c => {
        const stats = computeCustomerStats(c.CustomerID, orders);
        return cleanRecordForSync({ ...c, TotalSpend: stats.totalSpend });
      }),
      settings: settingsToBackup
    };

    const response = await fetch(gasUrl, {
      method: "POST",
      headers: { "Content-Type": "text/plain;charset=utf-8" },
      body: JSON.stringify(payload)
    });

    const res = await response.json();
    if (res.status !== "success") throw new Error(res.message || "Failed to push data to Google Sheets.");

    await markAllAsSynced("products", products);
    await markAllAsSynced("orders", orders);
    await markAllAsSynced("customers", customers);

    appSettings.LastSheetsBackupDate = todayStr;
    const sTx = db.transaction("settings", "readwrite");
    const sStore = sTx.objectStore("settings");
    for (const [k, v] of Object.entries(appSettings)) {
      sStore.put({ key: k, value: v, _syncStatus: "synced" });
    }
    await new Promise(r => { sTx.oncomplete = r; });

    localStorage.setItem(KEYS.LAST_DAILY_BACKUP, todayStr);
    localStorage.setItem(KEYS.KNOWN_CLOUD_COUNTS, JSON.stringify({
      products: products.length,
      orders: orders.length,
      customers: customers.length
    }));

    // Share the backup clock with the other device via Supabase
    pushSettingsToSupabase();

    isAutoBackupSkipped = false;
    autoBackupSkipReason = "";
    await emitSyncState();
    return res;
  }

  async function runDailyAutoBackupCheck() {
    const todayStr = new Date().toISOString().slice(0, 10);
    const localLast = localStorage.getItem(KEYS.LAST_DAILY_BACKUP) || "";
    const sharedLast = String(appSettings.LastSheetsBackupDate || "");

    // If either this device or the other device (via Supabase) already backed up today, skip!
    if (localLast === todayStr || sharedLast === todayStr) {
      isAutoBackupSkipped = false;
      autoBackupSkipReason = "";
      localStorage.setItem(KEYS.LAST_DAILY_BACKUP, todayStr);
      await emitSyncState();
      return;
    }

    const gasUrl = getGasEndpointUrl();
    if (!gasUrl) {
      isAutoBackupSkipped = true;
      autoBackupSkipReason = "Google Apps Script Web App URL is not configured in Settings";
      await emitSyncState();
      return;
    }

    if (!navigator.onLine) {
      isAutoBackupSkipped = true;
      autoBackupSkipReason = "Device is currently offline";
      await emitSyncState();
      return;
    }

    try {
      const [products, orders] = await Promise.all([dbGetAll("products"), dbGetAll("orders")]);
      if (products.length === 0 && orders.length === 0) {
        isAutoBackupSkipped = true;
        autoBackupSkipReason = "Local catalog has 0 records (empty database protection)";
        await emitSyncState();
        return;
      }

      const rawCached = localStorage.getItem(KEYS.KNOWN_CLOUD_COUNTS);
      if (rawCached) {
        const cached = JSON.parse(rawCached);
        if (cached.products && products.length < cached.products) {
          isAutoBackupSkipped = true;
          autoBackupSkipReason = `Local products count (${products.length}) is less than cloud records (${cached.products})`;
          await emitSyncState();
          return;
        }
        if (cached.orders && orders.length < cached.orders) {
          isAutoBackupSkipped = true;
          autoBackupSkipReason = `Local orders count (${orders.length}) is less than cloud records (${cached.orders})`;
          await emitSyncState();
          return;
        }
      }

      await uploadToGoogleSheets();
      console.log("✅ Daily auto-backup completed successfully.");
    } catch (err) {
      console.warn("Daily auto-backup failed:", err);
      isAutoBackupSkipped = true;
      autoBackupSkipReason = err.message || "Network error";
      await emitSyncState();
    }
  }

  async function connectAndHydrateFromGas(url) {
    const cleanUrl = (url || "").trim();
    if (!cleanUrl) throw new Error("Please enter your Google Apps Script URL.");
    const res = await fetch(cleanUrl, { method: "GET" });
    const json = await res.json();
    if (json.status !== "success") throw new Error(json.message || "Failed to fetch settings.");

    localStorage.setItem(KEYS.GAS_URL, cleanUrl);
    const settings = (json.data && json.data.settings) || {};
    if (settings.SupabaseUrl && settings.SupabaseAnonKey) {
      localStorage.setItem(KEYS.SB_URL, cleanCredential(settings.SupabaseUrl));
      localStorage.setItem(KEYS.SB_KEY, cleanCredential(settings.SupabaseAnonKey));
    }

    const tx = db.transaction("settings", "readwrite");
    const sStore = tx.objectStore("settings");
    Object.keys(settings).forEach(k => {
      appSettings[k] = settings[k];
      sStore.put({ key: k, value: settings[k], _syncStatus: "synced" });
    });
    await new Promise(r => { tx.oncomplete = r; });

    callbacks.onSettingsChange(appSettings);
    initSupabaseClient();
    const counts = await forceFullSupabaseHydration();
    return counts;
  }

  // =========================================================================
  // SERVICE WORKER REGISTRATION (For Android Chrome Install & Offline Shell)
  // =========================================================================
  function registerServiceWorker() {
    if ("serviceWorker" in navigator && (location.protocol === "https:" || location.hostname === "localhost" || location.hostname === "127.0.0.1")) {
      navigator.serviceWorker.register("./sw.js").catch(err => {
        console.warn("Service Worker registration skipped:", err);
      });
    }
  }

  // =========================================================================
  // BOOTSTRAP
  // =========================================================================
  async function init(userCallbacks = {}) {
    callbacks = { ...callbacks, ...userCallbacks };
    await initDatabase();
    await loadLocalSettings();
    initSupabaseClient();
    registerServiceWorker();

    // Schedule daily Sheets auto-backup check 30s after boot
    setTimeout(runDailyAutoBackupCheck, 30000);
    return db;
  }


  // =========================================================================
  // CUSTOMER RESOLUTION & MERGE (Single Source of Truth)
  // =========================================================================
  function buildCustomerMap(customers) {
    return new Map((customers || []).map(c => [String(c.CustomerID || "").trim(), c]));
  }

  function resolveOrderCustomer(order, customerMap) {
    const cid = String(order?.CustomerID || "").trim();
    const cust = cid && customerMap ? customerMap.get(cid) : null;
    if (cust) {
      return {
        CustomerID: cust.CustomerID,
        FullName: cust.FullName || order?.CustomerName || "Unknown Customer",
        Phone: cust.Phone || order?.Phone || "",
        DefaultAddress: cust.DefaultAddress || "",
        TownshipCity: cust.TownshipCity || "",
        isLinked: true
      };
    }
    return {
      CustomerID: cid,
      FullName: order?.CustomerName || (cid ? `ID: ${cid}` : "Unknown Customer"),
      Phone: order?.Phone || "",
      DefaultAddress: order?.DeliveryAddress || "",
      TownshipCity: order?.TownshipCity || "",
      isLinked: false
    };
  }

  async function mergeCustomers(primaryId, duplicateId) {
    const pId = String(primaryId || "").trim();
    const dId = String(duplicateId || "").trim();
    if (!pId || !dId) throw new Error("Both primary and duplicate customer IDs are required.");
    if (pId === dId) throw new Error("Cannot merge a customer profile with itself.");

    const [customers, orders] = await Promise.all([
      dbGetAll("customers"),
      dbGetAll("orders")
    ]);

    const primary = customers.find(c => c.CustomerID === pId);
    const duplicate = customers.find(c => c.CustomerID === dId);
    if (!primary) throw new Error("Primary customer profile not found.");
    if (!duplicate) throw new Error("Duplicate customer profile not found.");

    const timestamp = new Date().toISOString();

    // Combine remarks/aliases so old duplicate names remain searchable
    const remarkParts = [];
    if (primary.Remark && primary.Remark.trim()) remarkParts.push(primary.Remark.trim());
    if (duplicate.FullName && duplicate.FullName.trim() && duplicate.FullName.trim().toLowerCase() !== (primary.FullName || "").trim().toLowerCase()) {
      remarkParts.push(`Merged: ${duplicate.FullName.trim()}`);
    }
    if (duplicate.Remark && duplicate.Remark.trim() && !remarkParts.includes(duplicate.Remark.trim())) {
      remarkParts.push(duplicate.Remark.trim());
    }

    const updatedPrimary = {
      ...primary,
      Phone: (primary.Phone || "").trim() || (duplicate.Phone || "").trim(),
      TownshipCity: (primary.TownshipCity || "").trim() || (duplicate.TownshipCity || "").trim(),
      DefaultAddress: (primary.DefaultAddress || "").trim() || (duplicate.DefaultAddress || "").trim(),
      Remark: remarkParts.join(" | "),
      _syncStatus: "pending_upload"
    };

    // Reassign all orders from duplicateId -> primaryId
    const reassignedOrders = [];
    const mergedAllOrders = orders.map(o => {
      if (o.CustomerID === dId) {
        const updated = {
          ...o,
          CustomerID: pId,
          CustomerName: updatedPrimary.FullName,
          Phone: updatedPrimary.Phone,
          LastModified: timestamp,
          _syncStatus: "pending_upload"
        };
        reassignedOrders.push(updated);
        return updated;
      }
      return o;
    });

    const stats = computeCustomerStats(pId, mergedAllOrders);
    updatedPrimary.TotalSpend = stats.totalSpend;
    updatedPrimary.LastOrderDate = stats.lastOrderDate || primary.LastOrderDate || duplicate.LastOrderDate || timestamp;

    // Single IndexedDB transaction: update primary, reassign orders, delete duplicate
    await new Promise((resolve, reject) => {
      const tx = db.transaction(["customers", "orders"], "readwrite");
      const cStore = tx.objectStore("customers");
      const oStore = tx.objectStore("orders");

      cStore.put(updatedPrimary);
      reassignedOrders.forEach(o => oStore.put(o));
      cStore.delete(dId);

      tx.oncomplete = () => resolve(true);
      tx.onerror = (e) => reject(e.target.error);
    });

    // Delete duplicate from Supabase so future pulls never restore it
    let deletedInCloud = false;
    if (supabaseClient && navigator.onLine) {
      const { error } = await supabaseClient.from("customers").delete().eq("customer_id", dId);
      if (!error) deletedInCloud = true;
      else console.warn("Supabase duplicate delete failed:", error);
      await pushPendingToSupabase();
    }

    callbacks.onCustomersChange();
    callbacks.onOrdersChange();
    await emitSyncState();

    return {
      primary: updatedPrimary,
      reassignedCount: reassignedOrders.length,
      deletedInCloud
    };
  }


  // =========================================================================
  // REPRICE STOCK BY NEW YUAN RATE (Option 1: Keep Original Cost & Baseline)
  // =========================================================================
  function getOriginalPriceBackup(product) {
    const backups = (appSettings && appSettings.OriginalPriceBackups && typeof appSettings.OriginalPriceBackups === "object")
      ? appSettings.OriginalPriceBackups
      : {};
    const entry = backups[product.ProductID];
    const origSell = (product.OriginalSellingPrice !== undefined && product.OriginalSellingPrice !== null && Number(product.OriginalSellingPrice) > 0)
      ? Number(product.OriginalSellingPrice)
      : (entry && Number(entry.selling) > 0 ? Number(entry.selling) : null);
    const origWs = (product.OriginalWholesalePrice !== undefined && product.OriginalWholesalePrice !== null && Number(product.OriginalWholesalePrice) > 0)
      ? Number(product.OriginalWholesalePrice)
      : (entry && Number(entry.wholesale) > 0 ? Number(entry.wholesale) : null);
    return { origSell, origWs };
  }

  async function previewRepriceByYuanRate({ newYuanRate, inStockOnly = true, typeFilter = "All" } = {}) {
    const rate = parseFloat(newYuanRate);
    if (!rate || rate <= 0) throw new Error("Please enter a valid positive Yuan rate.");

    const products = await dbGetAll("products");
    const rows = [];

    for (const p of products) {
      if (inStockOnly && (Number(p.Stock) || 0) <= 0) continue;
      if (typeFilter && typeFilter !== "All" && p.Type !== typeFilter) continue;

      const buyingYuan = parseFloat(p.BuyingYuan) || 0;
      if (buyingYuan <= 0) continue; // Cannot reprice by Yuan rate without BuyingYuan

      const calc = calculatePricing({
        buyingYuan,
        supplierPct: p.SupplierPct || 0,
        yuanRate: rate,
        cargoFee: p.CargoFee || appSettings.DefaultCargoFee || 2500
      });

      const oldSell = Number(p.SellingPrice) || 0;
      const oldWs = Number(p.WholesalePrice) || 0;
      const newSell = calc.sellingPriceSuggested;
      const newWs = calc.wholesaleSuggested;
      const { origSell, origWs } = getOriginalPriceBackup(p);

      rows.push({
        ProductID: p.ProductID,
        Name_MM: p.Name_MM || p.ProductID,
        Type: p.Type || "",
        Size: p.Size || "",
        Stock: Number(p.Stock) || 0,
        BuyingYuan: buyingYuan,
        OriginalSellingPrice: origSell !== null ? origSell : oldSell,
        OriginalWholesalePrice: origWs !== null ? origWs : oldWs,
        OldSellingPrice: oldSell,
        OldWholesalePrice: oldWs,
        NewSellingPrice: newSell,
        NewWholesalePrice: newWs,
        Changed: (newSell !== oldSell) || (newWs !== oldWs)
      });
    }

    return rows;
  }

  async function applyRepriceByYuanRate({ newYuanRate, inStockOnly = true, typeFilter = "All" } = {}) {
    const rows = await previewRepriceByYuanRate({ newYuanRate, inStockOnly, typeFilter });
    if (rows.length === 0) return { updatedCount: 0, skippedCount: 0 };

    const products = await dbGetAll("products");
    const pMap = new Map(products.map(p => [p.ProductID, p]));
    const backups = { ...(appSettings.OriginalPriceBackups || {}) };
    const timestamp = new Date().toISOString();

    let updatedCount = 0;
    const toPut = [];

    for (const r of rows) {
      const p = pMap.get(r.ProductID);
      if (!p) continue;

      // Save original selling prices ONCE so repeated rate jumps don't overwrite the true baseline
      const { origSell, origWs } = getOriginalPriceBackup(p);
      const lockedOrigSell = origSell !== null ? origSell : (Number(p.SellingPrice) || 0);
      const lockedOrigWs = origWs !== null ? origWs : (Number(p.WholesalePrice) || 0);

      if (!backups[p.ProductID]) {
        backups[p.ProductID] = { selling: lockedOrigSell, wholesale: lockedOrigWs };
      }

      if (r.Changed || p.OriginalSellingPrice === undefined) {
        p.OriginalSellingPrice = lockedOrigSell;
        p.OriginalWholesalePrice = lockedOrigWs;
        p.SellingPrice = r.NewSellingPrice;
        p.WholesalePrice = r.NewWholesalePrice;
        // Historical YuanRate, CargoFee, TotalCapital stay frozen for accurate Gross Profit!
        p.LastModified = timestamp;
        p._syncStatus = "pending_upload";
        toPut.push(p);
        updatedCount++;
      }
    }

    if (toPut.length > 0) {
      await new Promise((resolve, reject) => {
        const tx = db.transaction("products", "readwrite");
        const store = tx.objectStore("products");
        toPut.forEach(p => store.put(p));
        tx.oncomplete = () => resolve(true);
        tx.onerror = (e) => reject(e.target.error);
      });
    }

    await persistUpdatedSettings({ OriginalPriceBackups: backups });
    callbacks.onProductsChange();
    await emitSyncState();
    pushPendingToSupabase();

    return { updatedCount, totalScanned: rows.length };
  }

  async function restoreOriginalPrices({ inStockOnly = false, typeFilter = "All" } = {}) {
    const products = await dbGetAll("products");
    const backups = { ...(appSettings.OriginalPriceBackups || {}) };
    const timestamp = new Date().toISOString();
    const toPut = [];

    for (const p of products) {
      if (inStockOnly && (Number(p.Stock) || 0) <= 0) continue;
      if (typeFilter && typeFilter !== "All" && p.Type !== typeFilter) continue;

      const { origSell, origWs } = getOriginalPriceBackup(p);
      if (origSell === null && origWs === null) continue;

      let changed = false;
      if (origSell !== null && Number(p.SellingPrice) !== origSell) {
        p.SellingPrice = origSell;
        changed = true;
      }
      if (origWs !== null && Number(p.WholesalePrice) !== origWs) {
        p.WholesalePrice = origWs;
        changed = true;
      }
      if (changed) {
        p.LastModified = timestamp;
        p._syncStatus = "pending_upload";
        toPut.push(p);
      }
    }

    if (toPut.length > 0) {
      await new Promise((resolve, reject) => {
        const tx = db.transaction("products", "readwrite");
        const store = tx.objectStore("products");
        toPut.forEach(p => store.put(p));
        tx.oncomplete = () => resolve(true);
        tx.onerror = (e) => reject(e.target.error);
      });
    }

    callbacks.onProductsChange();
    await emitSyncState();
    pushPendingToSupabase();
    return { restoredCount: toPut.length };
  }


  // =========================================================================
  // WEB BLUETOOTH 80mm ESC/POS THERMAL PRINTER (Raster Image for Burmese Text)
  // =========================================================================
  const BLE_PRINTER_SERVICES = [
    "000018f0-0000-1000-8000-00805f9b34fb",
    "0000ffe0-0000-1000-8000-00805f9b34fb",
    "e7810a71-73ae-499d-8c15-faa9aef0c3f2",
    "49535343-fe7d-4ae5-8fa9-9fafd205e455",
    "0000ff00-0000-1000-8000-00805f9b34fb",
    "0000ae30-0000-1000-8000-00805f9b34fb",
    "0000af30-0000-1000-8000-00805f9b34fb",
    "00001800-0000-1000-8000-00805f9b34fb"
  ];

  let btDevice = null;
  let btCharacteristic = null;

  function isThermalPrinterConnected() {
    return !!(btDevice && btDevice.gatt && btDevice.gatt.connected && btCharacteristic);
  }

  function getThermalPrinterName() {
    return btDevice ? (btDevice.name || "Bluetooth Printer") : "";
  }

  function hasSavedThermalPrinter() {
    return !!(btDevice && btDevice.gatt);
  }

  async function findWritableCharacteristic(device) {
    const server = await device.gatt.connect();
    const services = await server.getPrimaryServices();
    for (const svc of services) {
      const chars = await svc.getCharacteristics();
      for (const ch of chars) {
        if (ch.properties.writeWithoutResponse || ch.properties.write) {
          return ch;
        }
      }
    }
    return null;
  }

  async function reconnectThermalPrinter() {
    if (isThermalPrinterConnected()) {
      return { name: getThermalPrinterName() };
    }
    if (!btDevice || !btDevice.gatt) {
      throw new Error("NO_SAVED_DEVICE");
    }
    const foundChar = await findWritableCharacteristic(btDevice);
    if (!foundChar) {
      try { btDevice.gatt.disconnect(); } catch (e) {}
      throw new Error("No writable print characteristic found on reconnect.");
    }
    btCharacteristic = foundChar;
    await emitSyncState();
    return { name: getThermalPrinterName() };
  }

  async function connectThermalPrinter() {
    if (!navigator.bluetooth) {
      throw new Error("Web Bluetooth is not supported in this browser. Use Chrome on Android (HTTPS).");
    }

    const device = await navigator.bluetooth.requestDevice({
      acceptAllDevices: true,
      optionalServices: BLE_PRINTER_SERVICES
    });

    device.addEventListener("gattserverdisconnected", () => {
      btCharacteristic = null;
      emitSyncState();
    });

    const server = await device.gatt.connect();
    const services = await server.getPrimaryServices();

    let foundChar = null;
    for (const svc of services) {
      const chars = await svc.getCharacteristics();
      for (const ch of chars) {
        if (ch.properties.writeWithoutResponse || ch.properties.write) {
          foundChar = ch;
          break;
        }
      }
      if (foundChar) break;
    }

    if (!foundChar) {
      device.gatt.disconnect();
      throw new Error("Connected, but no writable print characteristic was found on this printer.");
    }

    btDevice = device;
    btCharacteristic = foundChar;
    await emitSyncState();
    return { name: getThermalPrinterName() };
  }

  function disconnectThermalPrinter() {
    try {
      if (btDevice && btDevice.gatt && btDevice.gatt.connected) {
        btDevice.gatt.disconnect();
      }
    } catch (e) {}
    btCharacteristic = null;
    emitSyncState();
  }

  let isPrintingThermal = false;

  async function writeBleChunks(dataBytes, chunkSize = null) {
    if (!isThermalPrinterConnected()) throw new Error("Thermal printer is not connected.");
    const canWriteNoResp = !!(btCharacteristic.properties.writeWithoutResponse && btCharacteristic.writeValueWithoutResponse);
    const step = chunkSize || (canWriteNoResp ? 240 : 120);
    const delayMs = canWriteNoResp ? 3 : 6;
    for (let i = 0; i < dataBytes.length; i += step) {
      const slice = dataBytes.slice(i, i + step);
      if (canWriteNoResp) {
        await btCharacteristic.writeValueWithoutResponse(slice);
      } else {
        await btCharacteristic.writeValue(slice);
      }
      if (delayMs > 0) await new Promise(r => setTimeout(r, delayMs));
    }
  }

  function canvasToEscPosRaster(canvas, threshold = 165) {
    const width = canvas.width;
    const height = canvas.height;
    const bytesPerRow = Math.ceil(width / 8);
    const ctx = canvas.getContext("2d");
    const imgData = ctx.getImageData(0, 0, width, height).data;

    // GS v 0 m xL xH yL yH d1...dk
    const header = [
      0x1D, 0x76, 0x30, 0x00,
      bytesPerRow & 0xFF, (bytesPerRow >> 8) & 0xFF,
      height & 0xFF, (height >> 8) & 0xFF
    ];

    const raster = new Uint8Array(header.length + bytesPerRow * height);
    raster.set(header, 0);

    let offset = header.length;
    for (let y = 0; y < height; y++) {
      for (let bx = 0; bx < bytesPerRow; bx++) {
        let byte = 0;
        for (let bit = 0; bit < 8; bit++) {
          const x = bx * 8 + bit;
          if (x < width) {
            const pIdx = (y * width + x) * 4;
            const a = imgData[pIdx + 3];
            const lum = a < 128 ? 255 : (0.299 * imgData[pIdx] + 0.587 * imgData[pIdx + 1] + 0.114 * imgData[pIdx + 2]);
            if (lum < threshold) {
              byte |= (0x80 >> bit);
            }
          }
        }
        raster[offset++] = byte;
      }
    }
    return raster;
  }

  async function printElementToThermal(element, { widthDots = 576, feedLines = 3, autoCut = true, threshold = 165 } = {}) {
    if (!isThermalPrinterConnected()) {
      throw new Error("NOT_CONNECTED");
    }
    if (isPrintingThermal) {
      throw new Error("PRINT_IN_PROGRESS");
    }
    if (typeof global.html2canvas === "undefined") {
      throw new Error("html2canvas library is missing.");
    }
    if (!element) {
      throw new Error("Receipt element not found.");
    }

    isPrintingThermal = true;
    try {
      // Clone receipt into a clean offscreen white container at exact 80mm dot width (576px)
      const wrapper = document.createElement("div");
      wrapper.style.position = "fixed";
      wrapper.style.left = "-9999px";
      wrapper.style.top = "0";
      wrapper.style.width = `${widthDots}px`;
      wrapper.style.background = "#ffffff";
      wrapper.style.color = "#000000";
      wrapper.style.padding = "10px 18px";
      wrapper.style.fontFamily = "'Segoe UI', 'Padauk', Arial, sans-serif";
      wrapper.style.fontSize = "21px";
      wrapper.style.lineHeight = "1.28";
      wrapper.style.boxSizing = "border-box";

      const clone = element.cloneNode(true);
      clone.style.display = "block";
      clone.style.visibility = "visible";
      clone.style.position = "static";
      clone.style.width = "100%";
      clone.style.maxWidth = "none";
      clone.querySelectorAll("table").forEach(t => {
        t.style.width = "100%";
        t.style.fontSize = "19px";
        t.style.borderCollapse = "collapse";
      });
      clone.querySelectorAll("th, td").forEach(cell => {
        cell.style.padding = "3px 2px";
      });
      clone.querySelectorAll("img").forEach(img => {
        img.style.maxHeight = "75px";
      });

      wrapper.appendChild(clone);
      document.body.appendChild(wrapper);

      let canvas;
      try {
        canvas = await global.html2canvas(wrapper, {
          scale: 1,
          width: widthDots,
          backgroundColor: "#ffffff",
          useCORS: true,
          logging: false
        });
      } finally {
        document.body.removeChild(wrapper);
      }

      // Ensure canvas width is exact multiple of 8 for ESC/POS raster
      const targetW = Math.floor(canvas.width / 8) * 8;
      let printCanvas = canvas;
      if (canvas.width !== targetW) {
        printCanvas = document.createElement("canvas");
        printCanvas.width = targetW;
        printCanvas.height = canvas.height;
        const pctx = printCanvas.getContext("2d");
        pctx.fillStyle = "#ffffff";
        pctx.fillRect(0, 0, targetW, canvas.height);
        pctx.drawImage(canvas, 0, 0);
      }

      const initCmd = new Uint8Array([0x1B, 0x40]); // ESC @
      const rasterCmd = canvasToEscPosRaster(printCanvas, threshold);
      const feedCmd = new Uint8Array([0x1B, 0x64, Math.max(0, Math.min(10, feedLines))]); // ESC d n
      const cutCmd = autoCut ? new Uint8Array([0x1D, 0x56, 0x42, 0x00]) : new Uint8Array([]); // GS V 66 0

      await writeBleChunks(initCmd);
      await writeBleChunks(rasterCmd);
      await writeBleChunks(feedCmd);
      if (cutCmd.length > 0) await writeBleChunks(cutCmd);

      return true;
    } finally {
      isPrintingThermal = false;
    }
  }

  global.Core = {
    KEYS,
    DEFAULT_SETTINGS,
    init,
    getDb,
    getSettings,
    getSupabaseClient: () => supabaseClient,
    dbGetAll,
    dbGet,
    dbPut,
    smartMergeCollection,
    markAllAsSynced,
    persistUpdatedSettings,
    getUnsavedCounts,
    emitSyncState,
    // Supabase
    initSupabaseClient,
    testSupabaseConnection,
    pushPendingToSupabase,
    pushSettingsToSupabase,
    pullSupabaseDeltas,
    forceFullSupabaseHydration,
    migrateLocalMasterToSupabase,
    // Google Sheets
    getGasEndpointUrl,
    testGasEndpointConnection,
    downloadFromGoogleSheets,
    uploadToGoogleSheets,
    runDailyAutoBackupCheck,
    connectAndHydrateFromGas,
    // Math & Helpers
    cleanRecordForSync,
    normalizePaidStatus,
    roundUpToThousand,
    cleanColorCode,
    generateTimestampId,
    generateNextSalesId,
    generateNextItemCode,
    generateNextCustomerId,
    calculatePricing,
    calculateDiscount,
    computeCustomerStats,
    computeAnalytics,
    buildCustomerMap,
    resolveOrderCustomer,
    mergeCustomers,
    getOriginalPriceBackup,
    previewRepriceByYuanRate,
    applyRepriceByYuanRate,
    restoreOriginalPrices,
    // Thermal Printer (Web Bluetooth ESC/POS)
    isThermalPrinterConnected,
    getThermalPrinterName,
    hasSavedThermalPrinter,
    reconnectThermalPrinter,
    connectThermalPrinter,
    disconnectThermalPrinter,
    printElementToThermal
  };
})(window);
