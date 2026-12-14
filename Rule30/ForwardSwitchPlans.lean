import Rule30.ForwardSwitchCone

/-!
Every phase and every admissible three-bit return has dates for both
writes, both reads and a final correction. The correction toggles C
by an affine function of the initial A and B. Its two coefficients
have XOR equal to the two-period carry.
-/
namespace Rule30.ForwardSwitch
open ForwardReach ForwardBalance

structure Correction where
  finish : Nat
  slope : Bool
  bias : Bool
  deriving DecidableEq, Repr

structure Schedule where
  load : Nat
  write : Nat
  route : Nat
  reload : Nat
  second : Nat
  test : Nat
  firstSign : Bool
  swap : Bool
  nextSign : Bool
  secondSign : Bool
  testSign : Bool
  endings : List Correction
  deriving DecidableEq, Repr

def Correction.mask (r : Correction) (power a b : Bool) :=
  r.bias ^^ (r.slope && b) ^^ ((power ^^ r.slope) && a)

def Correction.step (r : Correction) (power : Bool) (v : Triple) : Triple :=
  ⟨!v.a,!v.b,v.c ^^ r.mask power v.a v.b⟩

def Schedule.first (s : Schedule) (v : Frame) := v.raw.a ^^ s.firstSign
def Schedule.next (s : Schedule) (v : Frame) := v.raw.a ^^ s.nextSign
def Schedule.other (s : Schedule) (v : Frame) := v.raw.a ^^ s.secondSign
def Schedule.payload (s : Schedule) (v : Frame) := v.data.get (s.first v)
def Schedule.routeTo (s : Schedule) (v : Frame) := s.payload v ^^ s.swap

def Both (s : Schedule) (l w t u y z : Frame) :=
  s.first w=l.raw.a ∧ w.data=l.data.toggle l.raw.a ∧
  t.targets=w.targets.toggle (s.routeTo w) ∧
  s.next u=(!l.raw.a) ∧ u.data=w.data ∧
  s.other y=s.next u ∧ y.data=u.data.toggle (s.next u) ∧
  z.raw.a=y.raw.a ∧ z.raw.b=y.raw.b ∧
  z.raw.d=(y.raw.d ^^ (y.data.get (s.other y) ^^ s.testSign))

/-- The phase and first coefficient select the six early dates.
The remaining three coefficients index the corrections in each row. -/
def table (p : Fin 32) (flip : Bool) : Schedule :=
  match p.val,flip with
  | 0,false => ⟨62,1008,1208,1242,1262,1290,true,true,true,true,true,
     [⟨1390,false,false⟩,⟨1554,false,true⟩,⟨1328,true,true⟩,⟨1358,true,false⟩,⟨1432,false,true⟩,⟨1386,false,false⟩,⟨1362,true,false⟩,⟨1508,true,true⟩]⟩
  | 0,true => ⟨213,437,1181,1219,1273,1457,true,true,false,true,true,
     [⟨1579,true,false⟩,⟨1573,true,false⟩,⟨1529,false,true⟩,⟨1533,false,true⟩,⟨1713,true,true⟩,⟨1601,true,true⟩,⟨1597,false,false⟩,⟨1481,false,false⟩]⟩
  | 1,false => ⟨319,905,1433,1491,1559,1701,false,true,true,false,true,
     [⟨1705,true,false⟩,⟨1843,true,true⟩,⟨1763,false,true⟩,⟨1751,false,false⟩,⟨1837,true,true⟩,⟨1731,true,false⟩,⟨1827,false,false⟩,⟨1831,false,true⟩]⟩
  | 1,true => ⟨13,337,589,631,891,1003,false,false,true,false,false,
     [⟨1057,true,true⟩,⟨1063,true,false⟩,⟨1123,false,true⟩,⟨1291,false,false⟩,⟨1145,true,false⟩,⟨1051,true,true⟩,⟨1131,false,false⟩,⟨1427,false,true⟩]⟩
  | 2,false => ⟨59,643,923,975,991,1141,false,false,false,false,true,
     [⟨1147,true,false⟩,⟨1143,true,false⟩,⟨1397,false,true⟩,⟨1213,false,true⟩,⟨1195,true,true⟩,⟨1187,true,true⟩,⟨1197,false,false⟩,⟨1325,false,false⟩]⟩
  | 2,true => ⟨490,606,1390,1414,1596,1690,true,false,false,false,true,
     [⟨1712,false,true⟩,⟨1818,false,true⟩,⟨1768,true,false⟩,⟨1796,true,false⟩,⟨1720,false,false⟩,⟨1726,false,false⟩,⟨1946,true,true⟩,⟨1938,true,true⟩]⟩
  | 3,false => ⟨264,1238,1286,1310,1550,1572,true,false,true,true,true,
     [⟨1646,false,true⟩,⟨1700,false,true⟩,⟨1734,true,true⟩,⟨1616,true,true⟩,⟨1592,false,false⟩,⟨1614,false,false⟩,⟨1642,true,false⟩,⟨1580,true,false⟩]⟩
  | 3,true => ⟨55,175,275,277,663,821,true,false,false,true,true,
     [⟨935,true,true⟩,⟨873,true,true⟩,⟨829,false,false⟩,⟨897,false,false⟩,⟨1123,true,false⟩,⟨881,true,false⟩,⟨847,false,true⟩,⟨1071,false,true⟩]⟩
  | 4,false => ⟨107,575,687,705,769,829,true,true,true,true,true,
     [⟨911,true,true⟩,⟨985,true,false⟩,⟨841,false,true⟩,⟨845,false,false⟩,⟨919,true,false⟩,⟨883,true,true⟩,⟨1093,false,false⟩,⟨981,false,true⟩]⟩
  | 4,true => ⟨71,1259,1387,1529,1539,1613,false,true,true,true,true,
     [⟨1675,true,true⟩,⟨1869,true,true⟩,⟨1637,false,false⟩,⟨1767,false,false⟩,⟨1735,true,false⟩,⟨1789,true,false⟩,⟨1721,false,true⟩,⟨1687,false,true⟩]⟩
  | 5,false => ⟨293,419,575,685,719,903,false,true,false,false,true,
     [⟨985,true,true⟩,⟨989,true,true⟩,⟨1019,false,false⟩,⟨1025,false,false⟩,⟨915,true,false⟩,⟨909,true,false⟩,⟨1143,false,true⟩,⟨907,false,true⟩]⟩
  | 5,true => ⟨99,257,477,647,809,1207,true,true,false,false,false,
     [⟨1283,true,false⟩,⟨1287,true,false⟩,⟨1383,false,true⟩,⟨1281,false,true⟩,⟨1491,true,true⟩,⟨1263,true,true⟩,⟨1277,false,false⟩,⟨1209,false,false⟩]⟩
  | 6,false => ⟨206,294,802,812,832,940,false,false,true,true,true,
     [⟨1108,false,true⟩,⟨948,false,false⟩,⟨976,true,true⟩,⟨962,true,false⟩,⟨944,false,false⟩,⟨1340,false,true⟩,⟨1106,true,false⟩,⟨1166,true,true⟩]⟩
  | 6,true => ⟨108,486,646,650,928,1276,false,false,true,false,true,
     [⟨1294,false,false⟩,⟨1322,false,true⟩,⟨1462,true,false⟩,⟨1296,true,true⟩,⟨1310,false,true⟩,⟨1376,false,false⟩,⟨1374,true,true⟩,⟨1312,true,false⟩]⟩
  | 7,false => ⟨66,280,744,768,808,1152,false,true,true,false,true,
     [⟨1184,false,true⟩,⟨1188,false,true⟩,⟨1160,true,false⟩,⟨1210,true,false⟩,⟨1422,false,false⟩,⟨1196,false,false⟩,⟨1406,true,true⟩,⟨1202,true,true⟩]⟩
  | 7,true => ⟨357,399,899,913,1175,1301,false,false,true,false,true,
     [⟨1321,true,false⟩,⟨1575,true,false⟩,⟨1327,false,false⟩,⟨1675,false,false⟩,⟨1561,true,true⟩,⟨1317,true,true⟩,⟨1459,false,true⟩,⟨1405,false,true⟩]⟩
  | 8,false => ⟨103,1231,1331,1371,1445,1715,true,false,false,false,true,
     [⟨1861,true,true⟩,⟨1873,true,false⟩,⟨1959,false,false⟩,⟨1723,false,true⟩,⟨1731,true,false⟩,⟨1799,true,true⟩,⟨1785,false,true⟩,⟨1745,false,false⟩]⟩
  | 8,true => ⟨151,697,1229,1243,1479,1497,false,false,false,true,false,
     [⟨1505,true,true⟩,⟨1581,true,true⟩,⟨1535,false,true⟩,⟨1717,false,true⟩,⟨1517,true,false⟩,⟨1523,true,false⟩,⟨1587,false,false⟩,⟨1709,false,false⟩]⟩
  | 9,false => ⟨194,276,384,404,880,964,true,true,false,true,true,
     [⟨1014,false,true⟩,⟨1018,false,true⟩,⟨1214,true,false⟩,⟨1054,true,false⟩,⟨1156,false,false⟩,⟨996,false,false⟩,⟨1166,true,true⟩,⟨994,true,true⟩]⟩
  | 9,true => ⟨16,158,350,534,670,710,false,false,true,false,true,
     [⟨790,false,true⟩,⟨1254,false,false⟩,⟨822,true,true⟩,⟨1052,true,false⟩,⟨742,false,false⟩,⟨828,false,true⟩,⟨712,true,false⟩,⟨726,true,true⟩]⟩
  | 10,false => ⟨24,134,998,1038,1118,1252,true,false,false,false,false,
     [⟨1258,false,false⟩,⟨1254,false,false⟩,⟨1292,true,true⟩,⟨1296,true,true⟩,⟨1730,false,true⟩,⟨1272,false,true⟩,⟨1328,true,false⟩,⟨1366,true,false⟩]⟩
  | 10,true => ⟨6,298,1086,1154,1494,1514,true,true,false,false,true,
     [⟨1526,false,false⟩,⟨1520,false,true⟩,⟨1542,true,true⟩,⟨1728,true,false⟩,⟨1516,false,true⟩,⟨1544,false,false⟩,⟨1594,true,false⟩,⟨1528,true,true⟩]⟩
  | 11,false => ⟨56,200,340,362,878,1086,false,false,true,true,true,
     [⟨1090,false,false⟩,⟨1142,false,false⟩,⟨1100,true,true⟩,⟨1322,true,true⟩,⟨1556,false,true⟩,⟨1368,false,true⟩,⟨1204,true,false⟩,⟨1130,true,false⟩]⟩
  | 11,true => ⟨3,125,613,809,847,931,true,true,false,false,false,
     [⟨1203,true,false⟩,⟨999,true,false⟩,⟨1319,false,false⟩,⟨1239,false,false⟩,⟨937,true,true⟩,⟨933,true,true⟩,⟨1081,false,true⟩,⟨1085,false,true⟩]⟩
  | 12,false => ⟨1,333,1433,1477,1567,1829,true,false,true,false,false,
     [⟨1941,true,true⟩,⟨1979,true,true⟩,⟨1987,false,true⟩,⟨1917,false,true⟩,⟨1983,true,false⟩,⟨1891,true,false⟩,⟨1869,false,false⟩,⟨1847,false,false⟩]⟩
  | 12,true => ⟨36,142,914,916,1094,1152,true,true,true,false,true,
     [⟨1200,false,true⟩,⟨1294,false,false⟩,⟨1234,true,false⟩,⟨1280,true,true⟩,⟨1154,false,false⟩,⟨1286,false,true⟩,⟨1242,true,true⟩,⟨1168,true,false⟩]⟩
  | 13,false => ⟨2,348,964,1226,1534,1554,false,false,false,false,false,
     [⟨1690,false,false⟩,⟨1568,false,true⟩,⟨1560,true,false⟩,⟨1830,true,true⟩,⟨1562,false,true⟩,⟨1832,false,false⟩,⟨1680,true,true⟩,⟨1684,true,false⟩]⟩
  | 13,true => ⟨29,53,409,427,445,657,true,true,true,true,true,
     [⟨753,true,false⟩,⟨749,true,true⟩,⟨1007,false,true⟩,⟨841,false,false⟩,⟨667,true,true⟩,⟨671,true,false⟩,⟨837,false,false⟩,⟨793,false,true⟩]⟩
  | 14,false => ⟨142,1214,1490,1584,1766,1798,false,true,false,false,true,
     [⟨1856,false,true⟩,⟨1814,false,true⟩,⟨2042,true,true⟩,⟨1902,true,true⟩,⟨2040,false,false⟩,⟨1900,false,false⟩,⟨1876,true,false⟩,⟨1868,true,false⟩]⟩
  | 14,true => ⟨211,835,1359,1571,1597,1645,true,false,false,true,false,
     [⟨1737,true,false⟩,⟨1677,true,true⟩,⟨1675,false,false⟩,⟨1671,false,true⟩,⟨1657,true,true⟩,⟨2031,true,false⟩,⟨1829,false,true⟩,⟨1659,false,false⟩]⟩
  | 15,false => ⟨30,638,1538,1648,1686,1786,true,false,false,false,true,
     [⟨1804,false,true⟩,⟨1800,false,false⟩,⟨1940,true,true⟩,⟨1896,true,false⟩,⟨1868,false,false⟩,⟨1880,false,true⟩,⟨1806,true,false⟩,⟨1928,true,true⟩]⟩
  | 15,true => ⟨105,259,859,863,1141,1215,true,false,true,false,false,
     [⟨1381,true,true⟩,⟨1219,true,false⟩,⟨1393,false,true⟩,⟨1383,false,false⟩,⟨1223,true,false⟩,⟨1243,true,true⟩,⟨1657,false,false⟩,⟨1321,false,true⟩]⟩
  | 16,false => ⟨11,359,483,567,729,853,false,false,true,true,true,
     [⟨901,true,false⟩,⟨855,true,false⟩,⟨899,false,true⟩,⟨857,false,true⟩,⟨1041,true,true⟩,⟨905,true,true⟩,⟨963,false,false⟩,⟨895,false,false⟩]⟩
  | 16,true => ⟨219,447,467,471,483,597,true,true,false,false,false,
     [⟨611,true,false⟩,⟨603,true,false⟩,⟨601,false,true⟩,⟨753,false,true⟩,⟨665,true,true⟩,⟨801,true,true⟩,⟨795,false,false⟩,⟨777,false,false⟩]⟩
  | 17,false => ⟨89,455,715,767,819,867,true,false,false,false,false,
     [⟨1165,true,false⟩,⟨905,true,false⟩,⟨911,false,false⟩,⟨945,false,false⟩,⟨913,true,true⟩,⟨1081,true,true⟩,⟨1279,false,true⟩,⟨907,false,true⟩]⟩
  | 17,true => ⟨8,378,758,868,1342,1372,true,false,false,true,true,
     [⟨1464,false,false⟩,⟨1806,false,true⟩,⟨1686,true,true⟩,⟨1552,true,false⟩,⟨1388,false,true⟩,⟨1670,false,false⟩,⟨1654,true,false⟩,⟨1538,true,true⟩]⟩
  | 18,false => ⟨31,301,1057,1127,1141,1195,false,true,false,true,true,
     [⟨1247,true,true⟩,⟨1277,true,false⟩,⟨1245,false,false⟩,⟨1361,false,true⟩,⟨1567,true,false⟩,⟨1301,true,true⟩,⟨1599,false,true⟩,⟨1489,false,false⟩]⟩
  | 18,true => ⟨148,260,520,640,764,806,true,false,false,false,true,
     [⟨1010,false,true⟩,⟨966,false,false⟩,⟨894,true,false⟩,⟨992,true,true⟩,⟨970,false,false⟩,⟨864,false,true⟩,⟨850,true,true⟩,⟨1086,true,false⟩]⟩
  | 19,false => ⟨202,390,982,998,1094,1168,true,true,false,true,true,
     [⟨1288,false,false⟩,⟨1292,false,false⟩,⟨1286,true,true⟩,⟨1204,true,true⟩,⟨1178,false,true⟩,⟨1174,false,true⟩,⟨1268,true,false⟩,⟨1342,true,false⟩]⟩
  | 19,true => ⟨221,495,947,955,1051,1109,true,true,true,true,true,
     [⟨1121,true,false⟩,⟨1179,true,true⟩,⟨1467,false,false⟩,⟨1519,false,true⟩,⟨1139,true,true⟩,⟨1289,true,false⟩,⟨1257,false,true⟩,⟨1137,false,false⟩]⟩
  | 20,false => ⟨7,187,791,807,837,1053,true,true,true,false,false,
     [⟨1297,true,true⟩,⟨1285,true,false⟩,⟨1157,false,false⟩,⟨1381,false,true⟩,⟨1163,true,false⟩,⟨1235,true,true⟩,⟨1165,false,true⟩,⟨1203,false,false⟩]⟩
  | 20,true => ⟨36,298,470,522,696,866,true,true,true,false,false,
     [⟨904,false,false⟩,⟨1136,false,false⟩,⟨886,true,true⟩,⟨900,true,true⟩,⟨1114,false,true⟩,⟨874,false,true⟩,⟨948,true,false⟩,⟨1116,true,false⟩]⟩
  | 21,false => ⟨82,152,344,446,598,688,false,true,false,false,true,
     [⟨700,false,true⟩,⟨824,false,true⟩,⟨752,true,true⟩,⟨748,true,true⟩,⟨742,false,false⟩,⟨696,false,false⟩,⟨702,true,false⟩,⟨726,true,false⟩]⟩
  | 21,true => ⟨98,232,1684,1692,1716,1824,false,false,true,true,true,
     [⟨1902,false,false⟩,⟨1898,false,true⟩,⟨1926,true,true⟩,⟨2048,true,false⟩,⟨1940,false,true⟩,⟨1924,false,false⟩,⟨1908,true,false⟩,⟨2028,true,true⟩]⟩
  | 22,false => ⟨51,119,611,613,767,1057,true,false,true,true,true,
     [⟨1473,true,true⟩,⟨1129,true,false⟩,⟨1113,false,true⟩,⟨1101,false,false⟩,⟨1247,true,false⟩,⟨1121,true,true⟩,⟨1217,false,false⟩,⟨1079,false,true⟩]⟩
  | 22,true => ⟨21,261,457,471,617,691,false,false,true,true,true,
     [⟨699,true,false⟩,⟨821,true,false⟩,⟨1107,false,false⟩,⟨765,false,false⟩,⟨775,true,true⟩,⟨1187,true,true⟩,⟨769,false,true⟩,⟨797,false,true⟩]⟩
  | 23,false => ⟨6,508,860,900,1012,1020,false,true,true,true,true,
     [⟨1130,false,true⟩,⟨1208,false,true⟩,⟨1242,true,false⟩,⟨1284,true,false⟩,⟨1058,false,false⟩,⟨1098,false,false⟩,⟨1178,true,true⟩,⟨1384,true,true⟩]⟩
  | 23,true => ⟨26,60,732,736,772,894,false,false,false,true,true,
     [⟨984,false,false⟩,⟨1254,false,true⟩,⟨1010,true,true⟩,⟨1006,true,false⟩,⟨1176,false,true⟩,⟨988,false,false⟩,⟨942,true,false⟩,⟨1248,true,true⟩]⟩
  | 24,false => ⟨106,184,732,764,914,1122,false,false,true,true,false,
     [⟨1214,false,true⟩,⟨1174,false,true⟩,⟨1128,true,true⟩,⟨1194,true,true⟩,⟨1234,false,false⟩,⟨1192,false,false⟩,⟨1294,true,false⟩,⟨1134,true,false⟩]⟩
  | 24,true => ⟨3,737,1205,1215,1479,1553,true,false,false,true,true,
     [⟨1655,true,false⟩,⟨1561,true,true⟩,⟨1673,false,true⟩,⟨1639,false,false⟩,⟨1565,true,true⟩,⟨1591,true,false⟩,⟨1559,false,false⟩,⟨1555,false,true⟩]⟩
  | 25,false => ⟨28,374,1118,1182,1280,1298,false,false,true,false,true,
     [⟨1414,false,true⟩,⟨1410,false,false⟩,⟨1334,true,true⟩,⟨1460,true,false⟩,⟨1330,false,false⟩,⟨1300,false,true⟩,⟨1416,true,false⟩,⟨1308,true,true⟩]⟩
  | 25,true => ⟨181,487,663,685,713,941,false,true,true,false,false,
     [⟨947,true,true⟩,⟨971,true,true⟩,⟨1003,false,false⟩,⟨1057,false,false⟩,⟨1019,true,false⟩,⟨943,true,false⟩,⟨1053,false,true⟩,⟨1021,false,true⟩]⟩
  | 26,false => ⟨397,725,1249,1303,1327,1529,false,true,true,false,false,
     [⟨1677,true,true⟩,⟨1559,true,false⟩,⟨1547,false,false⟩,⟨1733,false,true⟩,⟨1565,true,false⟩,⟨1743,true,true⟩,⟨1581,false,true⟩,⟨1741,false,false⟩]⟩
  | 26,true => ⟨118,192,388,470,570,642,true,true,false,true,true,
     [⟨656,false,false⟩,⟨848,false,true⟩,⟨918,true,true⟩,⟨702,true,false⟩,⟨746,false,true⟩,⟨742,false,false⟩,⟨722,true,false⟩,⟨828,true,true⟩]⟩
  | 27,false => ⟨30,324,1060,1088,1108,1320,false,false,true,true,false,
     [⟨1334,false,false⟩,⟨1382,false,true⟩,⟨1554,true,false⟩,⟨1432,true,true⟩,⟨1342,false,true⟩,⟨1488,false,false⟩,⟨1332,true,true⟩,⟨1372,true,false⟩]⟩
  | 27,true => ⟨124,220,400,542,664,1298,true,false,false,false,false,
     [⟨1310,false,true⟩,⟨1456,false,true⟩,⟨1398,true,true⟩,⟨1464,true,true⟩,⟨1384,false,false⟩,⟨1512,false,false⟩,⟨1416,true,false⟩,⟨1556,true,false⟩]⟩
  | 28,false => ⟨30,1076,1116,1118,1250,1338,true,true,false,false,true,
     [⟨1388,false,true⟩,⟨1648,false,false⟩,⟨1470,true,false⟩,⟨1340,true,true⟩,⟨1396,false,false⟩,⟨1480,false,true⟩,⟨1394,true,true⟩,⟨1514,true,false⟩]⟩
  | 28,true => ⟨17,113,749,797,849,973,true,true,true,false,false,
     [⟨1221,true,true⟩,⟨1041,true,false⟩,⟨1537,false,false⟩,⟨999,false,true⟩,⟨989,true,false⟩,⟨985,true,true⟩,⟨1039,false,true⟩,⟨1351,false,false⟩]⟩
  | 29,false => ⟨3,657,1621,1723,1791,1813,false,true,false,true,false,
     [⟨1827,true,false⟩,⟨1823,true,true⟩,⟨1829,false,true⟩,⟨1891,false,false⟩,⟨2099,true,true⟩,⟨1877,true,false⟩,⟨1855,false,false⟩,⟨1911,false,true⟩]⟩
  | 29,true => ⟨18,752,832,986,1066,1234,false,false,true,false,false,
     [⟨1236,false,true⟩,⟨1288,false,true⟩,⟨1276,true,false⟩,⟨1328,true,false⟩,⟨1498,false,false⟩,⟨1444,false,false⟩,⟨1350,true,true⟩,⟨1280,true,true⟩]⟩
  | 30,false => ⟨62,880,932,934,1054,1102,false,true,false,false,true,
     [⟨1136,false,false⟩,⟨1150,false,false⟩,⟨1138,true,true⟩,⟨1142,true,true⟩,⟨1486,false,true⟩,⟨1168,false,true⟩,⟨1270,true,false⟩,⟨1166,true,false⟩]⟩
  | 30,true => ⟨16,476,548,578,796,884,false,false,true,true,true,
     [⟨1108,false,false⟩,⟨950,false,true⟩,⟨902,true,true⟩,⟨908,true,false⟩,⟨1276,false,true⟩,⟨1736,false,false⟩,⟨1014,true,false⟩,⟨896,true,true⟩]⟩
  | _,false => ⟨164,180,292,390,780,878,false,true,true,true,false,
     [⟨1092,false,true⟩,⟨1030,false,true⟩,⟨1114,true,true⟩,⟨1014,true,true⟩,⟨968,false,false⟩,⟨894,false,false⟩,⟨906,true,false⟩,⟨978,true,false⟩]⟩
  | _,true => ⟨68,314,1114,1120,1212,1220,true,false,false,true,true,
     [⟨1228,false,false⟩,⟨1252,false,true⟩,⟨1482,true,false⟩,⟨1226,true,true⟩,⟨1284,false,true⟩,⟨1244,false,false⟩,⟨1408,true,true⟩,⟨1328,true,false⟩]⟩

def correction (p : Fin 32) (m : Mode) :=
  (table p m.flip).endings.getD (m.index.val/2) ⟨0,false,false⟩

def Local (p : Fin 32) (flip : Bool) :=
  let s := table p flip
  s.load<s.write ∧ s.write<s.route ∧ s.route<s.reload ∧ s.reload<s.second ∧
  s.second<s.test ∧ ∀ j e,
    let f := observe p j e
    Both s (f s.load) (f s.write) (f s.route) (f s.reload) (f s.second) (f s.test)

def Ending (p : Fin 32) (m : Mode) :=
  let s := table p m.flip
  let r := correction p m
  s.test<r.finish ∧ r.finish≤2099 ∧ ∀ j : Fin 16,
    let a := entry p true j s.load
    let b := entry p true j r.finish
    b=r.step m.twice a ∧
    ∀ z, entry p true ((m.apply (take (bits j.val))).withLast z).index s.load=b

def Valid (p : Fin 32) := (∀ a, Local p a) ∧ (∀ i, Ending p (mode i))

end Rule30.ForwardSwitch
