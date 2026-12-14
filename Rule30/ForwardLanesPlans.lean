import Rule30.ForwardBroadcast

/-!
Two active command rays are adjacent, but their arrivals are separated
by 185 or 186 ticks. Bring both to one four-bit load, then let each choose
which of two payload cells to change. The second command sees the
actual result of the first. The resulting C is reloaded unchanged.
-/
namespace Rule30.ForwardLanes
open ForwardReach ForwardBalance ForwardSwitch

/-- True is the even ray, 400 positions behind the moving edge. -/
def firstLane (p : Fin 32) := decide (16≤p.val)
def offset (p : Fin 32) (lane : Bool) := if lane then (if firstLane p then 201 else 202) else 16

structure Schedule where
  load : Nat
  first : Nat
  second : Nat
  close : Nat
  before : Nat
  after : Nat
  signA : Bool
  signB : Bool
  left : Bool
  right : Bool
  flip : Bool
  swap : Bool
  deriving DecidableEq, Repr

def high (w : Cells) : Pair := ⟨w.c,w.d⟩

def Schedule.main (s : Schedule) (a : Bool) := a ^^ s.left
def Schedule.mix (s : Schedule) (mu : Bool) := !(mu ^^ s.flip)

def Schedule.other (s : Schedule) (mu a b : Bool) :=
  b ^^ (s.mix mu && a) ^^ s.right

def Schedule.act (s : Schedule) (mu : Bool) (v : Triple) : Triple :=
  ⟨!v.a, v.b ^^ s.flip, v.c ^^ s.main v.a ^^ s.other mu v.a v.b⟩

def Schedule.address (s : Schedule) (v : Triple) := v.c ^^ s.swap

/-- Arrival class, then the four Boolean coefficients of Mode.index. -/
def choices (p : Fin 32) : List Schedule :=
  match p.val with
  | 0 =>
    [⟨1027,1589,1723,1785,1832,1940,true,false,false,false,true,true⟩,
     ⟨243,1079,2043,2121,445,625,true,true,false,true,false,true⟩,
     ⟨837,1245,1599,1671,859,1051,true,false,false,false,true,false⟩,
     ⟨399,635,1737,1879,715,1167,false,false,false,false,false,false⟩,
     ⟨464,706,1148,1298,683,879,true,false,false,false,true,false⟩,
     ⟨420,520,644,934,683,879,false,false,false,false,false,true⟩,
     ⟨464,706,1362,1448,683,879,true,false,false,false,true,false⟩,
     ⟨456,710,1366,1480,480,1556,true,false,false,false,false,true⟩,
     ⟨729,1027,1583,1833,751,1283,true,false,false,false,true,false⟩,
     ⟨837,1245,1599,1619,859,1051,true,false,false,false,false,false⟩,
     ⟨631,787,1631,1793,715,1167,true,false,false,false,true,false⟩,
     ⟨543,1469,1721,1849,1223,1251,false,false,false,false,false,true⟩,
     ⟨390,854,1496,1496,410,1142,true,false,false,false,true,true⟩,
     ⟨464,706,1148,1304,683,879,true,false,false,false,false,false⟩,
     ⟨506,1342,1352,1362,683,879,false,true,false,false,true,true⟩,
     ⟨464,706,1362,1898,683,879,true,false,false,false,false,false⟩]
  | 1 =>
    [⟨635,1205,1541,1601,1062,1518,true,false,false,false,true,true⟩,
     ⟨513,829,1063,1159,1118,1522,false,false,false,false,false,false⟩,
     ⟨513,829,1063,1171,1118,1522,false,false,false,false,true,false⟩,
     ⟨1357,1497,1569,1827,1667,1775,false,false,false,false,false,false⟩,
     ⟨462,896,1074,1074,541,925,true,false,false,false,true,true⟩,
     ⟨1026,1056,1910,1998,1341,1481,true,false,false,false,false,false⟩,
     ⟨492,782,1280,1444,960,1072,true,false,false,false,true,false⟩,
     ⟨492,782,1280,1788,960,1072,true,false,false,false,false,false⟩,
     ⟨815,1415,1461,1547,884,1684,false,true,false,false,true,true⟩,
     ⟨829,1197,1583,1705,1168,1588,false,false,false,false,false,false⟩,
     ⟨461,1279,1907,1917,1118,1522,false,true,false,false,true,false⟩,
     ⟨445,767,1301,1453,472,1188,true,true,false,false,false,true⟩,
     ⟨1026,1056,1910,1916,1341,1481,true,false,false,false,true,false⟩,
     ⟨970,1650,1936,1954,1341,1481,false,false,false,false,false,true⟩,
     ⟨970,1650,2112,2122,1341,1481,false,false,false,false,true,true⟩,
     ⟨254,1210,1534,1686,541,925,false,false,false,false,false,false⟩]
  | 2 =>
    [⟨985,1117,1419,1779,1080,1376,true,false,false,false,false,false⟩,
     ⟨755,1049,1961,2085,775,1859,true,true,false,false,true,true⟩,
     ⟨859,1145,1365,1491,1367,2071,true,true,false,false,false,true⟩,
     ⟨985,1117,1419,1633,1080,1376,true,false,false,false,true,false⟩,
     ⟨858,1084,1568,1646,891,1239,false,false,false,false,false,true⟩,
     ⟨350,1052,1626,1666,356,620,false,false,false,false,true,false⟩,
     ⟨256,1050,1268,1382,429,441,false,false,false,false,false,false⟩,
     ⟨256,1050,1268,1444,429,441,false,false,false,false,true,false⟩,
     ⟨655,1363,2017,2017,723,1251,true,false,false,false,false,true⟩,
     ⟨859,1145,1365,1479,1367,2071,true,true,false,false,true,true⟩,
     ⟨755,1049,1961,2057,775,1859,true,true,false,false,false,true⟩,
     ⟨415,573,729,731,425,705,false,true,false,false,true,true⟩,
     ⟨350,1052,1590,1608,356,620,false,false,false,false,false,false⟩,
     ⟨858,1084,1568,1614,891,1239,false,false,false,false,true,true⟩,
     ⟨890,1482,1628,1666,891,1239,false,true,false,false,false,false⟩,
     ⟨426,1538,1850,1850,891,1239,true,true,false,false,true,false⟩]
  | 3 =>
    [⟨243,591,901,917,614,670,false,false,false,false,true,true⟩,
     ⟨447,649,773,875,793,1533,false,true,false,false,false,false⟩,
     ⟨407,843,1473,1729,793,1533,false,false,false,false,true,true⟩,
     ⟨205,629,1103,1337,376,676,true,false,false,false,false,false⟩,
     ⟨638,838,1296,1372,652,1632,false,false,false,false,true,false⟩,
     ⟨638,838,1296,1306,652,1632,false,false,false,false,false,false⟩,
     ⟨516,1410,2024,2116,652,1632,true,true,false,false,true,true⟩,
     ⟨516,1410,2024,2072,652,1632,true,true,false,false,false,true⟩,
     ⟨551,819,1725,2023,793,1533,true,true,false,false,true,true⟩,
     ⟨235,801,1381,1553,614,670,true,true,false,false,false,true⟩,
     ⟨835,1327,1673,1811,934,1318,false,true,false,false,true,true⟩,
     ⟨509,999,1985,2103,994,1150,true,false,false,false,false,false⟩,
     ⟨334,454,462,592,1052,1236,false,false,false,false,true,false⟩,
     ⟨410,460,1826,1828,580,896,true,false,false,true,false,true⟩,
     ⟨638,838,1504,1950,652,1632,false,false,false,false,true,false⟩,
     ⟨410,460,1782,1840,580,896,true,false,false,true,false,true⟩]
  | 4 =>
    [⟨799,1103,1947,1973,1268,1328,false,true,false,false,false,false⟩,
     ⟨615,1203,1301,1301,1268,1328,true,false,false,false,true,true⟩,
     ⟨307,879,1605,1637,339,983,false,false,false,false,false,true⟩,
     ⟨699,819,963,979,1268,1328,true,true,false,false,true,true⟩,
     ⟨584,824,1392,1440,880,912,false,true,false,false,false,true⟩,
     ⟨1060,1674,1738,1992,1139,1591,false,true,false,false,true,false⟩,
     ⟨1470,1662,1846,1854,1783,1943,false,false,false,false,false,true⟩,
     ⟨282,1104,1658,1788,339,479,true,false,false,false,true,false⟩,
     ⟨1191,1249,1465,1475,1354,1922,false,true,false,false,false,false⟩,
     ⟨705,1551,1957,1993,706,818,true,false,false,false,true,true⟩,
     ⟨391,937,1035,1075,960,1940,true,true,false,false,false,true⟩,
     ⟨359,575,789,933,451,627,false,false,false,false,true,true⟩,
     ⟨1060,1674,1738,1910,1139,1591,false,true,false,false,false,false⟩,
     ⟨808,898,1482,1490,925,1401,false,false,false,false,true,true⟩,
     ⟨476,938,1656,1658,564,1336,false,false,false,false,false,false⟩,
     ⟨956,1044,1736,1992,1290,1854,false,true,false,false,true,false⟩]
  | 5 =>
    [⟨329,1181,1257,1603,704,916,false,false,false,false,false,false⟩,
     ⟨1267,1321,1839,2033,1786,1814,false,false,false,false,true,true⟩,
     ⟨1267,1321,1839,1885,1786,1814,false,false,false,false,false,true⟩,
     ⟨329,1181,1257,1277,704,916,false,false,false,false,true,false⟩,
     ⟨592,680,764,764,610,1570,false,false,false,false,false,true⟩,
     ⟨816,1044,2094,2104,1465,1565,false,false,false,false,true,true⟩,
     ⟨592,680,954,1020,610,1570,false,false,false,false,false,true⟩,
     ⟨934,1180,1438,1448,1465,1565,true,true,false,false,true,false⟩,
     ⟨407,901,997,1077,472,600,true,false,false,false,false,true⟩,
     ⟨407,901,963,983,472,600,true,false,false,true,true,true⟩,
     ⟨1017,1099,1889,1995,1189,1613,false,false,false,false,false,false⟩,
     ⟨419,717,763,1283,595,803,false,false,false,false,true,true⟩,
     ⟨514,758,876,876,798,1214,false,false,false,false,false,false⟩,
     ⟨332,854,2000,2020,798,1214,true,true,false,false,true,false⟩,
     ⟨934,1180,1438,1668,1465,1565,true,true,false,false,false,false⟩,
     ⟨456,1518,2094,2104,533,709,false,false,false,false,true,true⟩]
  | 6 =>
    [⟨885,959,1749,1903,1084,1392,true,true,false,false,true,true⟩,
     ⟨287,963,1573,1693,295,347,false,true,false,false,false,false⟩,
     ⟨885,959,1521,1663,1084,1392,true,true,false,false,true,true⟩,
     ⟨241,1031,1501,1511,295,347,false,false,false,false,false,false⟩,
     ⟨494,564,972,1010,508,1236,false,false,false,false,true,false⟩,
     ⟨648,1364,1504,1540,1000,1568,false,true,false,false,false,false⟩,
     ⟨260,1378,1544,1612,508,1236,false,true,false,false,true,true⟩,
     ⟨1016,1362,1654,1658,1225,1245,false,true,false,false,false,false⟩,
     ⟨241,1031,1501,1521,295,347,false,false,false,false,true,false⟩,
     ⟨885,959,1521,1523,1084,1392,true,true,false,false,false,true⟩,
     ⟨1769,1845,2053,2061,1894,2090,true,false,false,false,true,false⟩,
     ⟨885,959,1749,1935,1084,1392,true,true,false,false,false,true⟩,
     ⟨1628,1860,1894,1992,1763,1875,false,false,false,false,true,false⟩,
     ⟨494,564,972,1108,508,1236,false,false,false,false,false,false⟩,
     ⟨814,960,1116,1184,1000,1568,false,false,false,false,true,false⟩,
     ⟨260,1378,1544,1660,508,1236,false,true,false,false,false,true⟩]
  | 7 =>
    [⟨827,929,1515,1641,950,1554,false,true,false,false,true,false⟩,
     ⟨667,1473,1493,1593,950,1554,false,true,false,false,false,false⟩,
     ⟨425,763,1443,1539,500,948,true,false,false,false,true,false⟩,
     ⟨677,913,1671,2045,1223,1351,false,false,false,false,false,true⟩,
     ⟨320,590,1132,1184,551,827,false,true,false,false,true,false⟩,
     ⟨1192,1470,1676,1776,1609,1777,false,false,false,false,false,true⟩,
     ⟨216,892,1056,1430,629,657,false,false,false,false,true,true⟩,
     ⟨582,1264,1806,2090,629,657,true,true,false,false,false,true⟩,
     ⟨1343,1523,1653,1923,1397,1541,false,true,false,false,true,false⟩,
     ⟨519,571,909,1141,1223,1351,false,true,false,false,false,true⟩,
     ⟨677,913,1077,1077,1223,1351,false,false,false,false,true,true⟩,
     ⟨1087,1337,1969,2097,1397,1541,false,false,false,false,false,true⟩,
     ⟨316,594,1260,1560,391,883,false,true,false,false,true,true⟩,
     ⟨316,594,1260,1360,391,883,false,true,false,false,false,true⟩,
     ⟨958,1820,1896,1956,987,1015,false,false,false,false,true,false⟩,
     ⟨248,582,932,1126,629,649,true,true,false,false,false,true⟩]
  | 8 =>
    [⟨811,1359,1371,1379,1122,1730,true,true,false,false,false,true⟩,
     ⟨811,1359,1923,1939,1122,1730,true,true,false,false,true,true⟩,
     ⟨811,1359,1923,2051,1122,1730,true,true,false,false,false,true⟩,
     ⟨811,1359,1371,1475,1122,1730,true,true,false,false,true,true⟩,
     ⟨304,718,736,764,416,684,false,true,false,false,false,false⟩,
     ⟨304,718,736,772,416,684,false,true,false,false,true,false⟩,
     ⟨548,918,1164,1164,1123,1931,false,true,false,false,false,true⟩,
     ⟨296,890,1648,1648,350,694,false,false,false,false,true,true⟩,
     ⟨431,625,813,861,496,872,true,true,false,false,false,true⟩,
     ⟨309,463,1837,1933,496,872,false,false,false,false,true,true⟩,
     ⟨309,463,1837,1859,496,872,false,false,false,false,false,true⟩,
     ⟨455,1137,1837,1933,510,770,false,false,false,false,true,false⟩,
     ⟨992,1816,2100,2120,1123,1931,false,true,false,false,false,false⟩,
     ⟨474,860,1562,1758,745,1049,true,false,false,false,true,true⟩,
     ⟨1248,1694,2040,2124,1327,1951,false,false,false,false,false,true⟩,
     ⟨498,1084,1718,1754,643,851,true,true,false,false,true,false⟩]
  | 9 =>
    [⟨627,699,1123,1215,1800,1904,true,true,false,false,false,true⟩,
     ⟨1231,1755,1829,2059,2095,2123,true,true,false,false,true,false⟩,
     ⟨1231,1755,1829,1997,2095,2123,true,true,false,false,false,false⟩,
     ⟨715,1273,1593,1717,1077,1757,false,true,false,false,true,false⟩,
     ⟨1168,1872,1894,1904,1611,1671,false,true,false,false,false,false⟩,
     ⟨516,646,1564,1578,1046,1534,true,false,false,false,true,false⟩,
     ⟨766,846,1552,1690,1046,1534,false,true,false,false,false,true⟩,
     ⟨228,370,1504,1510,506,638,true,false,true,false,true,true⟩,
     ⟨1127,1239,2029,2071,1634,1734,true,true,false,false,false,true⟩,
     ⟨345,743,1399,1407,397,693,false,false,false,false,true,true⟩,
     ⟨345,743,1399,1499,397,693,false,false,false,false,false,true⟩,
     ⟨627,699,1123,1259,1800,1904,true,true,false,false,true,true⟩,
     ⟨786,1002,1964,1966,1046,1534,false,true,false,false,false,true⟩,
     ⟨786,1002,1964,2128,1046,1534,false,true,false,false,true,true⟩,
     ⟨1002,1710,1856,1966,1611,1671,false,true,false,false,false,true⟩,
     ⟨466,596,1108,1310,1046,1534,true,true,false,false,true,true⟩]
  | 10 =>
    [⟨497,1319,1491,1535,1131,1251,true,false,false,false,true,true⟩,
     ⟨535,773,2015,2077,1010,1066,false,true,false,false,false,true⟩,
     ⟨357,1199,1625,1781,1010,1066,false,false,false,false,true,false⟩,
     ⟨535,773,1265,1399,1010,1066,false,true,false,false,false,true⟩,
     ⟨752,1196,1488,1536,753,1413,false,true,false,false,true,false⟩,
     ⟨752,1196,1488,1856,753,1413,false,true,false,false,false,false⟩,
     ⟨282,818,1042,1042,1081,1213,false,false,false,false,true,false⟩,
     ⟨752,1196,1596,1596,753,1413,false,true,false,false,false,false⟩,
     ⟨535,773,1265,1419,1010,1066,false,true,false,false,true,true⟩,
     ⟨219,897,953,1399,422,562,false,true,false,false,false,true⟩,
     ⟨535,773,2015,2101,1010,1066,false,true,false,false,true,true⟩,
     ⟨647,785,1067,1175,1228,1404,true,false,false,false,false,true⟩,
     ⟨204,924,1322,1378,1081,1213,true,false,false,false,true,true⟩,
     ⟨282,818,1276,1730,1081,1213,false,false,false,false,false,false⟩,
     ⟨236,334,466,576,1091,1159,false,false,false,false,true,false⟩,
     ⟨576,1476,1538,1550,740,1000,true,true,false,false,false,true⟩]
  | 11 =>
    [⟨631,901,1767,1825,1366,1606,false,false,false,false,false,true⟩,
     ⟨557,885,1755,1823,568,684,false,true,false,false,true,true⟩,
     ⟨557,885,1755,1797,568,684,false,true,false,false,false,true⟩,
     ⟨789,1411,1791,1791,1040,1724,false,false,false,false,true,false⟩,
     ⟨280,1382,1414,1532,525,1089,true,true,false,true,false,false⟩,
     ⟨230,426,978,1136,352,404,true,true,false,false,true,true⟩,
     ⟨230,426,654,706,352,404,true,true,false,false,false,true⟩,
     ⟨718,876,1180,1270,1240,1492,true,false,false,false,true,true⟩,
     ⟨1249,1563,1595,1617,1483,1787,false,false,false,false,false,true⟩,
     ⟨523,1219,1291,1307,882,998,true,false,false,false,true,true⟩,
     ⟨523,1219,1291,1367,882,998,true,false,false,false,false,true⟩,
     ⟨1249,1563,1595,1649,1483,1787,false,false,false,false,true,true⟩,
     ⟨718,876,1188,1438,1240,1492,true,false,false,false,false,true⟩,
     ⟨1046,1480,1732,1872,1240,1492,true,true,false,false,true,false⟩,
     ⟨404,1478,1712,1824,525,1089,true,true,false,false,false,true⟩,
     ⟨328,976,1448,1634,352,404,false,true,false,false,true,false⟩]
  | 12 =>
    [⟨1271,1715,2025,2087,1472,1484,true,true,false,false,true,true⟩,
     ⟨249,481,861,927,347,623,false,false,false,false,false,false⟩,
     ⟨1365,1671,2021,2061,1472,1484,true,false,false,false,true,true⟩,
     ⟨585,1731,1905,2061,879,1671,true,true,false,false,false,true⟩,
     ⟨330,1660,1796,1890,641,1337,true,false,false,true,true,true⟩,
     ⟨440,1068,1110,1232,596,1204,true,false,false,false,false,false⟩,
     ⟨706,780,1280,1348,1071,1083,false,true,false,false,true,true⟩,
     ⟨672,1270,1814,1908,1071,1083,false,false,false,false,false,true⟩,
     ⟨585,1731,1905,1971,879,1671,true,true,false,false,true,true⟩,
     ⟨851,1103,1121,1171,1161,1433,false,false,false,false,false,false⟩,
     ⟨851,1103,1121,1387,1161,1433,false,false,false,false,true,false⟩,
     ⟨625,1107,1479,1509,879,1671,true,false,false,false,false,true⟩,
     ⟨302,1752,1776,1862,438,1082,true,true,false,false,true,false⟩,
     ⟨964,1048,1842,1996,1071,1083,true,false,false,false,false,true⟩,
     ⟨546,842,1724,1854,641,1337,true,true,false,false,true,true⟩,
     ⟨440,1068,1612,1730,596,1204,true,false,false,false,false,false⟩]
  | 13 =>
    [⟨1173,1521,1791,1893,1669,1765,true,false,false,false,true,true⟩,
     ⟨1319,1561,1743,1993,1726,1834,true,true,false,false,false,false⟩,
     ⟨783,1045,1351,1407,1456,1600,false,false,false,false,true,true⟩,
     ⟨427,1387,1711,1749,580,940,true,false,false,false,false,true⟩,
     ⟨1086,1374,1400,1400,1183,1367,true,false,false,false,true,false⟩,
     ⟨324,1432,1866,1904,854,1026,true,false,false,false,false,false⟩,
     ⟨580,718,1198,1278,1342,1386,false,false,false,false,true,false⟩,
     ⟨584,1590,1630,1646,887,1223,true,true,false,false,false,false⟩,
     ⟨427,1387,1711,1767,580,940,true,false,false,false,true,true⟩,
     ⟨645,807,1153,1505,1456,1600,false,true,false,false,false,true⟩,
     ⟨1319,1561,1743,1753,1726,1834,true,true,false,false,true,false⟩,
     ⟨645,807,1079,1137,1456,1600,false,true,false,false,false,true⟩,
     ⟨528,816,1482,1502,1342,1386,false,true,false,false,true,true⟩,
     ⟨528,816,1482,1734,1342,1386,false,true,false,false,false,true⟩,
     ⟨346,728,1866,1876,568,712,true,false,false,false,true,true⟩,
     ⟨652,922,1020,1132,1183,1367,false,true,false,false,false,true⟩]
  | 14 =>
    [⟨223,1205,1215,1231,225,373,false,false,false,false,false,true⟩,
     ⟨259,397,1161,1189,485,729,false,true,false,false,true,true⟩,
     ⟨255,393,1465,1667,940,1092,false,true,false,false,false,false⟩,
     ⟨223,1205,1215,1393,225,373,false,false,false,false,true,true⟩,
     ⟨1064,1110,1588,1630,1770,1850,false,false,false,false,false,true⟩,
     ⟨296,1018,1074,1788,975,1031,true,true,false,false,true,true⟩,
     ⟨1326,1788,1838,1844,1780,1864,false,false,false,false,false,true⟩,
     ⟨528,892,978,1012,559,1059,false,true,false,false,true,true⟩,
     ⟨207,359,451,571,485,729,true,true,false,true,false,false⟩,
     ⟨255,393,1465,1529,940,1092,false,true,false,false,true,false⟩,
     ⟨259,397,1161,1299,485,729,false,true,false,false,false,true⟩,
     ⟨549,1199,1301,1301,940,1092,false,false,false,false,true,true⟩,
     ⟨240,318,962,1000,312,1192,false,false,false,false,false,false⟩,
     ⟨240,318,962,1034,312,1192,false,false,false,false,true,false⟩,
     ⟨1236,1434,1816,1846,1402,1462,false,false,false,false,false,true⟩,
     ⟨354,1168,1252,1256,992,1296,true,false,false,false,true,true⟩]
  | 15 =>
    [⟨663,1571,1715,1729,699,1507,false,false,false,false,false,false⟩,
     ⟨471,491,999,999,699,1507,false,false,false,false,true,true⟩,
     ⟨471,491,1007,1235,699,1507,false,false,false,false,false,true⟩,
     ⟨663,1571,1715,1881,699,1507,false,false,false,false,true,false⟩,
     ⟨710,1346,1700,1820,718,1454,false,false,false,false,false,false⟩,
     ⟨380,1376,1530,1562,590,922,true,true,false,false,true,false⟩,
     ⟨344,470,746,1298,986,1102,true,true,false,false,false,false⟩,
     ⟨340,474,1588,1688,1249,1593,true,true,false,false,true,false⟩,
     ⟨503,1103,1489,1611,791,1183,false,false,false,false,false,true⟩,
     ⟨589,823,1157,1381,791,1183,true,true,false,false,true,false⟩,
     ⟨589,823,1157,1177,791,1183,true,true,false,false,false,false⟩,
     ⟨889,1243,1533,1551,1090,1682,false,false,false,false,true,true⟩,
     ⟨544,710,1764,1766,590,922,false,false,false,false,false,false⟩,
     ⟨270,1544,1754,2030,1249,1593,false,true,false,false,true,true⟩,
     ⟨314,974,1202,1232,318,1046,true,false,false,false,false,false⟩,
     ⟨344,470,746,918,986,1102,true,true,false,false,true,false⟩]
  | 16 =>
    [⟨469,1013,1399,1731,519,911,true,false,false,false,false,true⟩,
     ⟨1269,1431,1739,1849,1576,1704,true,false,false,false,true,false⟩,
     ⟨331,689,1745,1849,1162,1226,true,true,false,false,false,false⟩,
     ⟨335,583,903,993,519,911,false,true,false,false,true,false⟩,
     ⟨420,642,894,928,570,858,false,false,false,false,false,true⟩,
     ⟨268,450,950,1034,359,475,false,false,false,false,true,true⟩,
     ⟨268,450,852,890,359,475,false,false,false,false,false,true⟩,
     ⟨228,748,778,926,272,684,false,true,false,false,true,false⟩,
     ⟨437,1147,1181,1261,604,736,false,false,false,false,false,true⟩,
     ⟨937,1215,1445,1471,1290,1498,false,true,false,false,true,false⟩,
     ⟨937,1215,1445,1463,1290,1498,false,true,false,false,false,false⟩,
     ⟨469,1013,1399,1495,519,911,true,false,false,false,true,true⟩,
     ⟨268,450,950,966,359,475,false,false,false,false,false,true⟩,
     ⟨420,642,894,894,570,858,false,false,false,false,true,true⟩,
     ⟨426,740,1324,1408,735,799,true,true,false,false,false,false⟩,
     ⟨420,642,1080,1200,570,858,false,false,false,true,true,true⟩]
  | 17 =>
    [⟨299,1027,1057,1127,371,451,true,false,false,false,false,false⟩,
     ⟨299,1027,1299,1431,371,451,true,false,false,false,true,false⟩,
     ⟨1435,1875,1997,2059,1537,1933,false,true,false,false,false,true⟩,
     ⟨615,1033,2051,2115,1220,1588,false,false,false,false,true,false⟩,
     ⟨354,884,1440,1622,864,1084,false,false,false,false,false,true⟩,
     ⟨354,884,1440,1538,864,1084,false,false,false,false,true,true⟩,
     ⟨288,640,902,958,411,823,false,false,false,false,false,false⟩,
     ⟨586,842,1586,1616,864,1084,true,false,false,false,true,true⟩,
     ⟨749,1023,1121,1235,964,1412,true,false,false,false,false,true⟩,
     ⟨305,443,1573,1821,368,388,false,true,false,false,true,false⟩,
     ⟨1287,1641,1847,1849,1308,1788,false,false,false,false,false,false⟩,
     ⟨813,1425,1611,1709,1220,1588,true,true,false,false,true,true⟩,
     ⟨470,1622,1928,2106,889,909,true,false,false,false,false,true⟩,
     ⟨236,1314,2092,2100,411,823,false,true,false,false,true,true⟩,
     ⟨228,1650,1746,1862,411,823,true,false,false,false,false,true⟩,
     ⟨1344,1760,2080,2102,1881,2065,false,true,false,false,true,false⟩]
  | 18 =>
    [⟨803,1023,1561,1563,1043,1199,false,false,false,false,true,true⟩,
     ⟨707,1403,1677,1777,951,1415,true,true,false,false,false,true⟩,
     ⟨483,1815,1857,1875,670,890,true,true,false,false,true,false⟩,
     ⟨281,373,997,1053,319,355,false,true,false,false,false,true⟩,
     ⟨968,1020,1202,1310,999,1667,true,true,false,false,true,false⟩,
     ⟨1254,1810,1978,2044,1754,1894,false,true,false,false,false,true⟩,
     ⟨1230,1496,2074,2092,1821,2065,false,false,false,false,true,true⟩,
     ⟨528,914,996,1056,686,894,true,true,false,false,false,true⟩,
     ⟨885,1207,1599,1599,951,1415,false,false,false,false,true,true⟩,
     ⟨281,373,667,713,319,355,false,true,false,false,false,true⟩,
     ⟨281,373,667,873,319,355,false,true,false,false,true,true⟩,
     ⟨643,1073,1089,1281,951,1415,true,false,false,false,false,true⟩,
     ⟨590,726,888,888,686,894,false,false,false,false,true,false⟩,
     ⟨632,744,1066,1740,851,1191,false,false,false,false,false,true⟩,
     ⟨486,1092,1374,1398,851,1191,false,true,false,false,true,false⟩,
     ⟨486,1092,1374,1410,851,1191,false,true,false,false,false,false⟩]
  | 19 =>
    [⟨555,725,767,861,591,1239,true,false,false,false,false,false⟩,
     ⟨1113,1497,1519,1519,1138,1370,false,true,false,false,true,true⟩,
     ⟨749,1871,2023,2107,806,1542,false,false,false,false,false,true⟩,
     ⟨1083,1915,2053,2113,1156,1600,false,false,false,false,true,false⟩,
     ⟨852,1360,1444,1490,1099,1631,false,false,false,false,false,true⟩,
     ⟨852,1360,1444,1452,1099,1631,false,false,false,false,true,true⟩,
     ⟨566,644,1350,1366,1099,1631,true,false,false,false,false,true⟩,
     ⟨566,644,1350,1448,1099,1631,true,false,false,false,true,true⟩,
     ⟨657,767,899,953,679,731,true,false,false,false,false,true⟩,
     ⟨245,939,1741,2027,745,1425,true,false,false,false,true,false⟩,
     ⟨245,939,1741,1871,745,1425,true,false,false,false,false,false⟩,
     ⟨887,1125,1199,1633,1138,1370,true,true,false,false,true,true⟩,
     ⟨220,1206,1272,1424,724,896,true,false,false,false,false,false⟩,
     ⟨494,690,1126,1176,686,782,true,false,false,false,true,true⟩,
     ⟨852,1360,1720,1752,1099,1631,false,false,false,false,false,true⟩,
     ⟨494,690,924,1180,686,782,true,false,false,false,true,true⟩]
  | 20 =>
    [⟨275,311,543,543,498,886,false,true,false,false,true,false⟩,
     ⟨513,725,1903,1903,624,684,true,true,false,false,false,false⟩,
     ⟨297,403,1049,1055,819,863,false,false,false,false,true,true⟩,
     ⟨297,403,893,979,819,863,false,false,false,false,false,true⟩,
     ⟨594,822,1214,1294,1061,1917,false,true,false,false,true,false⟩,
     ⟨964,996,1082,1166,1711,1911,false,false,false,false,false,false⟩,
     ⟨964,996,1254,1254,1711,1911,false,false,false,false,true,false⟩,
     ⟨926,1262,1752,1752,1387,1863,true,true,false,false,false,false⟩,
     ⟨285,1093,1641,1675,819,863,true,false,false,false,true,false⟩,
     ⟨705,909,1761,1889,781,1113,true,true,false,false,false,true⟩,
     ⟨1147,1255,1423,1567,1244,1316,false,false,false,false,true,true⟩,
     ⟨917,1055,1761,1889,1387,1555,true,true,false,false,false,false⟩,
     ⟨310,808,1386,1386,496,1116,true,false,false,false,true,true⟩,
     ⟨594,822,1214,1302,1061,1917,false,true,false,false,false,false⟩,
     ⟨660,930,1108,1118,1711,1911,true,true,false,false,true,false⟩,
     ⟨660,930,1108,1178,1711,1911,true,true,false,false,false,false⟩]
  | 21 =>
    [⟨497,755,813,859,1642,2118,true,false,false,false,true,true⟩,
     ⟨1491,1617,1723,1763,1653,1725,false,true,false,false,false,true⟩,
     ⟨235,497,577,859,1103,1267,true,false,false,false,true,true⟩,
     ⟨497,755,1029,1217,1642,2118,true,false,false,false,false,true⟩,
     ⟨426,836,872,954,441,633,false,true,false,false,true,false⟩,
     ⟨204,518,1660,1734,207,735,true,true,false,false,false,true⟩,
     ⟨426,836,1038,1086,441,633,false,true,false,false,true,false⟩,
     ⟨524,702,880,1090,895,1955,true,true,false,false,false,true⟩,
     ⟨261,723,1451,1553,1103,1267,false,true,false,false,true,false⟩,
     ⟨945,1905,1955,1973,1479,1539,true,true,false,false,false,true⟩,
     ⟨291,925,949,1061,314,858,false,false,false,false,true,false⟩,
     ⟨1083,1359,1841,1841,1653,1725,false,false,false,false,false,false⟩,
     ⟨208,258,1992,2004,785,1169,true,false,false,false,true,true⟩,
     ⟨346,506,1222,1226,643,975,false,false,false,false,false,true⟩,
     ⟨230,1390,1400,1500,643,975,true,false,false,false,true,true⟩,
     ⟨426,836,1038,1056,441,633,false,true,false,false,false,false⟩]
  | 22 =>
    [⟨393,1639,1805,1935,784,1672,true,false,false,false,false,false⟩,
     ⟨695,1225,1709,1731,1135,1191,true,false,false,false,true,false⟩,
     ⟨675,1441,1895,1953,686,1678,false,false,false,false,false,false⟩,
     ⟨239,443,667,793,388,1240,false,true,false,false,true,true⟩,
     ⟨236,1746,1756,1758,501,1057,true,false,false,false,false,false⟩,
     ⟨690,870,1804,1812,707,987,false,true,false,false,true,true⟩,
     ⟨454,810,1224,1232,823,1319,true,false,false,false,false,false⟩,
     ⟨294,1232,1726,1822,501,1057,false,false,false,true,true,false⟩,
     ⟨695,1225,1649,1673,1135,1191,true,false,false,false,false,false⟩,
     ⟨247,459,1523,1613,388,1240,false,true,false,false,true,true⟩,
     ⟨695,1225,1709,1935,1135,1191,true,false,false,false,false,false⟩,
     ⟨481,1857,1895,1953,942,1034,false,true,false,false,true,true⟩,
     ⟨208,480,782,1120,314,478,true,false,false,false,false,false⟩,
     ⟨208,480,782,842,314,478,true,false,false,false,true,false⟩,
     ⟨662,1140,1976,2120,707,987,true,false,false,false,false,true⟩,
     ⟨454,810,1224,1224,823,1319,true,false,false,false,true,false⟩]
  | 23 =>
    [⟨247,709,1455,1789,261,1025,true,false,false,false,true,true⟩,
     ⟨687,1147,1781,1781,734,1210,false,true,false,false,false,true⟩,
     ⟨377,581,775,957,711,1015,true,false,false,false,true,false⟩,
     ⟨639,1647,1797,1855,689,733,false,false,false,false,false,true⟩,
     ⟨248,990,1278,1278,577,1017,false,true,false,false,true,false⟩,
     ⟨754,962,1478,1504,940,1264,true,true,false,false,false,false⟩,
     ⟨236,934,1290,1328,520,736,true,false,false,false,true,false⟩,
     ⟨968,1746,1954,1974,1725,2057,true,true,false,false,false,true⟩,
     ⟨797,1665,1739,2079,802,1498,true,false,false,false,true,false⟩,
     ⟨1123,1419,1915,1925,1487,1919,false,true,false,false,false,true⟩,
     ⟨1119,1553,1647,1845,1240,1596,false,false,false,false,true,true⟩,
     ⟨435,575,811,1221,671,1075,false,false,false,false,false,true⟩,
     ⟨236,934,1264,1362,520,736,true,false,false,false,true,false⟩,
     ⟨316,588,1022,1098,375,387,false,false,false,false,false,true⟩,
     ⟨634,1008,2014,2048,878,1234,false,false,false,false,true,false⟩,
     ⟨754,962,1730,1738,940,1264,true,true,false,false,false,false⟩]
  | 24 =>
    [⟨343,689,895,1069,385,917,false,false,false,false,false,true⟩,
     ⟨285,941,1099,1109,316,440,false,false,false,false,true,true⟩,
     ⟨333,513,1303,1711,572,836,false,false,false,false,false,false⟩,
     ⟨431,755,1873,1953,572,836,false,true,false,false,true,true⟩,
     ⟨996,1198,1784,1800,1273,1781,true,false,false,false,false,false⟩,
     ⟨400,1494,1604,1860,813,1233,false,true,false,false,true,true⟩,
     ⟨616,1480,1822,1898,883,967,false,false,false,false,false,false⟩,
     ⟨322,1354,1506,1516,902,1202,false,false,false,false,true,false⟩,
     ⟨223,309,1993,2121,241,473,false,false,false,false,false,true⟩,
     ⟨333,513,1303,1481,572,836,false,false,false,false,true,false⟩,
     ⟨289,937,2119,2119,608,1496,false,false,false,false,false,false⟩,
     ⟨457,1465,1639,1647,674,998,false,true,false,false,true,true⟩,
     ⟨582,1106,1472,1472,813,1233,false,false,false,false,false,true⟩,
     ⟨582,1106,1472,1476,813,1233,false,false,false,false,true,true⟩,
     ⟨550,744,1472,1594,554,650,true,false,false,false,false,false⟩,
     ⟨582,1106,1826,1844,813,1233,false,false,false,false,true,true⟩]
  | 25 =>
    [⟨607,1153,1265,1329,1122,1246,false,false,false,false,false,false⟩,
     ⟨651,1057,1335,1399,1122,1246,true,true,false,false,true,false⟩,
     ⟨651,1057,1335,1849,1122,1246,true,true,false,false,false,false⟩,
     ⟨607,1153,1265,1369,1122,1246,false,false,false,false,true,false⟩,
     ⟨758,826,1858,1860,1021,1565,false,false,false,false,false,false⟩,
     ⟨910,1102,1476,1518,943,1247,false,false,false,false,true,false⟩,
     ⟨758,826,1244,1250,1021,1565,false,false,false,false,false,false⟩,
     ⟨450,1192,1294,1336,510,722,true,true,false,false,true,true⟩,
     ⟨603,1149,1269,1273,1205,1409,false,false,false,false,false,false⟩,
     ⟨1057,1317,1383,1727,1205,1409,true,true,false,false,true,false⟩,
     ⟨349,1175,1551,1831,1001,1305,false,true,false,false,false,false⟩,
     ⟨603,1149,1269,1467,1205,1409,false,false,false,false,true,false⟩,
     ⟨910,1102,1476,1848,943,1247,false,false,false,false,false,false⟩,
     ⟨452,1262,1332,1376,550,1314,true,true,false,false,true,true⟩,
     ⟨450,1192,1294,1296,510,722,true,true,false,false,false,true⟩,
     ⟨242,1742,1898,1904,288,584,false,false,false,false,true,true⟩]
  | 26 =>
    [⟨733,1493,1733,1853,1393,1517,false,true,false,false,true,true⟩,
     ⟨1045,1395,1459,1463,1393,1517,true,true,false,false,false,false⟩,
     ⟨517,723,1923,2063,829,885,false,false,false,false,true,true⟩,
     ⟨311,1115,1453,1469,641,737,true,true,false,false,false,false⟩,
     ⟨810,1464,1526,1806,897,1609,true,false,false,false,true,true⟩,
     ⟨560,810,1352,1398,608,876,true,false,false,false,false,false⟩,
     ⟨1094,1478,1612,1718,1221,1429,false,false,false,false,true,true⟩,
     ⟨1042,1670,1806,1988,1561,1901,false,true,false,false,false,false⟩,
     ⟨559,679,1195,1223,829,885,false,true,false,false,true,false⟩,
     ⟨769,1227,1377,1403,800,1044,true,true,false,false,false,true⟩,
     ⟨671,1331,1819,1819,778,958,false,false,false,false,true,true⟩,
     ⟨309,947,1895,2109,341,1409,true,true,false,false,false,false⟩,
     ⟨560,810,1352,1360,608,876,true,false,false,false,true,false⟩,
     ⟨810,1464,1526,1682,897,1609,true,false,false,false,false,true⟩,
     ⟨748,1540,1846,1950,897,1609,false,false,false,false,true,true⟩,
     ⟨1050,1624,1634,1762,1759,2123,true,true,false,false,false,false⟩]
  | 27 =>
    [⟨617,741,791,813,852,1100,false,false,false,false,false,false⟩,
     ⟨677,901,1193,1193,776,1168,false,false,false,false,true,false⟩,
     ⟨451,817,1951,1989,852,1100,false,false,false,false,false,true⟩,
     ⟨677,901,1173,1439,776,1168,false,false,false,false,true,false⟩,
     ⟨362,616,692,700,363,1303,true,true,false,true,false,true⟩,
     ⟨622,1348,1474,1684,668,1052,false,false,false,false,true,true⟩,
     ⟨626,1352,1572,1648,1307,1647,false,false,false,false,false,false⟩,
     ⟨622,1348,1676,1694,668,1052,false,false,false,false,true,true⟩,
     ⟨677,901,1173,1183,776,1168,false,false,false,false,false,false⟩,
     ⟨451,817,1951,2017,852,1100,false,false,false,false,true,true⟩,
     ⟨677,901,1193,1237,776,1168,false,false,false,false,false,false⟩,
     ⟨617,741,791,1193,852,1100,false,false,false,false,true,false⟩,
     ⟨622,1348,1474,1648,668,1052,false,false,false,false,false,true⟩,
     ⟨328,620,872,924,409,585,false,false,false,false,true,false⟩,
     ⟨622,1348,1676,1726,668,1052,false,false,false,false,false,true⟩,
     ⟨328,620,1778,1882,409,585,false,false,false,false,true,false⟩]
  | 28 =>
    [⟨483,721,905,1053,1226,1270,false,false,false,false,true,false⟩,
     ⟨597,1629,1759,1913,933,1473,false,true,false,false,false,true⟩,
     ⟨365,383,1825,2017,574,994,false,false,false,false,true,false⟩,
     ⟨217,271,1047,1319,574,994,false,false,false,false,false,false⟩,
     ⟨546,864,1266,1906,1140,1412,true,true,false,false,true,false⟩,
     ⟨704,1444,1656,1772,879,1327,true,true,false,false,false,false⟩,
     ⟨684,1054,1462,1462,1225,1413,false,false,false,false,true,true⟩,
     ⟨920,1190,1484,1540,1290,1890,true,true,false,false,false,true⟩,
     ⟨217,271,1047,1085,574,994,false,false,false,false,true,false⟩,
     ⟨523,1095,1777,1829,1226,1270,false,true,false,false,false,true⟩,
     ⟨775,1047,1467,1493,933,1473,false,false,false,false,true,false⟩,
     ⟨279,631,1403,1631,453,809,true,true,false,false,false,true⟩,
     ⟨958,1242,1582,1720,1225,1413,false,false,false,false,true,false⟩,
     ⟨486,568,642,796,623,759,false,true,false,false,false,true⟩,
     ⟨920,1190,1484,1906,1290,1890,true,true,false,false,true,true⟩,
     ⟨254,468,500,568,1140,1412,true,true,false,false,false,false⟩]
  | 29 =>
    [⟨325,613,1573,1671,602,786,false,false,false,false,true,false⟩,
     ⟨335,561,1903,2107,617,853,false,true,false,false,false,false⟩,
     ⟨727,985,1055,1087,1290,1454,false,false,false,false,true,true⟩,
     ⟨325,613,1535,1553,602,786,false,false,false,false,false,false⟩,
     ⟨492,1708,1728,1802,1237,1749,false,false,false,false,true,false⟩,
     ⟨492,1708,1728,1730,1237,1749,false,false,false,false,false,false⟩,
     ⟨1262,1688,1780,1798,1659,1715,false,false,false,false,true,false⟩,
     ⟨348,726,908,1030,1237,1749,true,true,false,false,false,false⟩,
     ⟨1155,1267,1355,1447,1290,1454,false,false,false,false,true,false⟩,
     ⟨329,633,903,913,602,794,false,true,false,false,false,true⟩,
     ⟨325,613,723,899,602,786,false,false,false,false,true,false⟩,
     ⟨1155,1267,1355,1393,1290,1454,false,false,false,false,false,false⟩,
     ⟨398,610,664,1050,845,1309,false,false,false,false,true,true⟩,
     ⟨398,610,664,902,845,1309,false,false,false,false,false,true⟩,
     ⟨604,802,1712,1748,1237,1749,true,false,false,false,true,true⟩,
     ⟨576,674,1356,1408,824,1080,true,true,false,false,false,false⟩]
  | 30 =>
    [⟨857,1257,1497,1497,1198,1486,true,true,false,true,false,false⟩,
     ⟨425,953,1071,1135,1367,1547,true,false,false,true,true,false⟩,
     ⟨311,533,801,899,564,1840,true,false,false,false,false,true⟩,
     ⟨1029,1067,1609,1609,1824,1956,true,true,false,false,true,false⟩,
     ⟨576,896,1250,1282,946,1178,false,true,false,true,false,true⟩,
     ⟨558,804,1008,1106,584,1060,true,false,false,false,true,true⟩,
     ⟨558,804,1088,1090,584,1060,true,false,false,false,false,true⟩,
     ⟨558,804,1882,1934,584,1060,true,false,false,true,true,true⟩,
     ⟨409,1339,1669,1669,1367,1547,false,true,false,true,false,true⟩,
     ⟨1029,1067,1897,2121,1824,1956,true,true,false,false,true,false⟩,
     ⟨425,953,1071,1267,1367,1547,true,false,false,true,false,false⟩,
     ⟨869,1085,1377,1565,1367,1547,false,true,false,false,true,false⟩,
     ⟨558,804,1008,1160,584,1060,true,false,false,false,false,true⟩,
     ⟨576,896,1622,1660,946,1178,false,true,false,false,true,true⟩,
     ⟨962,1478,1588,2022,1308,1368,false,false,false,false,false,false⟩,
     ⟨962,1478,1588,1652,1308,1368,false,false,false,false,true,false⟩]
  | _ =>
    [⟨369,1039,1175,1233,579,1059,true,true,false,false,true,true⟩,
     ⟨1475,2017,2111,2113,1660,1684,false,true,false,false,false,false⟩,
     ⟨321,1349,1501,1593,579,1059,false,true,false,false,true,false⟩,
     ⟨261,977,1861,1905,1045,1549,true,false,false,false,false,false⟩,
     ⟨480,638,1422,1712,758,846,false,false,false,false,true,false⟩,
     ⟨480,638,1422,1436,758,846,false,false,false,false,false,false⟩,
     ⟨430,708,1682,1752,688,1220,false,false,false,false,true,false⟩,
     ⟨442,484,894,898,758,846,false,true,false,false,false,true⟩,
     ⟨773,799,1585,1859,1045,1549,true,true,false,false,true,true⟩,
     ⟨321,1349,1501,1561,579,1059,false,true,false,false,false,false⟩,
     ⟨773,799,1715,1715,1045,1549,true,true,false,false,true,true⟩,
     ⟨369,1039,1175,1343,579,1059,true,true,false,false,false,true⟩,
     ⟨942,1702,1758,1942,1162,1602,false,false,false,false,true,true⟩,
     ⟨254,950,1340,1446,758,846,true,false,false,false,false,false⟩,
     ⟨254,950,1590,1646,758,846,true,false,false,false,true,false⟩,
     ⟨264,896,1022,1134,318,650,false,true,false,false,false,false⟩]

def plan (p : Fin 32) (m : Mode) : Schedule :=
  (choices p).getD m.index.val ⟨0,0,0,0,0,0,false,false,false,false,false,false⟩

def Toggles (s : Schedule) (mu : Bool) (l w y : Cells) (z : Triple) :=
  w.a=l.a ∧ w.b=l.b ∧
  high w=(high l).toggle (s.main l.a) ∧
  high y=(high w).toggle (s.other mu w.a w.b) ∧
  z=s.act mu (take l) ∧ z.c=y.c

def Writes (p : Fin 32) (m : Mode) :=
  let s := plan p m
  let r := sample (ForwardCarry.driver p true)
  202≤s.load ∧ s.load<s.first ∧ s.first<s.second ∧ s.second≤s.close ∧ s.close≤2128 ∧
  (m.twice=false → (r 0 s.close).c=(!(r 0 s.load).c)) ∧
  ∀ j : Fin 16,
    let a := r j s.load
    let v := r j s.first
    let w := r j s.second
    let z := take (r j s.close)
    a.a=((r j (offset p (firstLane p))).a ^^ s.signA) ∧
    a.b=((r j (offset p (!firstLane p))).b ^^ s.signB) ∧
    Toggles s m.twice a v w z ∧
    ∀ c, take (r ((m.apply (take (bits j.val))).withLast c).index s.load)=z

def Routes (p : Fin 32) (m : Mode) :=
  let s := plan p m
  s.load<s.before ∧ s.before<s.after ∧ s.after≤2128 ∧ ∀ a j,
    let f := observe p a j
    (f s.after).targets=(f s.before).targets.toggle (s.address (f s.load).low)

def Verified (p : Fin 32) :=
  (∀ j, Writes p (mode j)) ∧ (∀ j, Routes p (mode j))

end Rule30.ForwardLanes
