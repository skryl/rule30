import Rule30.ForwardSwitch

/-!
Across a blank interval a phase shift of eight reverses a write to
the second bit, then a write to the third. The ordinary branch also
returns all three bits and uses the returning third bit to choose
between two further toggles. Each schedule depends only on the phase
class and the three-bit return map.
-/
namespace Rule30.ForwardBroadcast
open ForwardReach ForwardBalance ForwardSwitch

structure Dates where
  load : Nat
  write : Nat
  result : Nat
  before : Nat
  after : Nat
  toggle : Bool
  signA : Bool
  signC : Bool
  bias : Bool
  swap : Bool
  deriving DecidableEq, Repr

def Dates.written (s : Dates) (v : Triple) : Triple :=
  ⟨(!v.a) ^^ s.signA, v.b ^^ s.toggle, v.c ^^ s.signC⟩

def Dates.finish (s : Dates) (mu : Bool) (v : Triple) : Triple :=
  ⟨!v.a, v.b ^^ s.toggle,
   v.c ^^ (v.b ^^ s.toggle) ^^ ((mu ^^ s.toggle) && v.a) ^^ s.bias⟩

def Dates.address (s : Dates) (v : Triple) := v.c ^^ s.swap

def other (p : Fin 32) : Fin 32 :=
  ⟨p.val/16*16+(8+p.val)%16, by omega⟩

/-- Rows ordered by the four Boolean coefficients of Mode.index. -/
def choices (p : Fin 32) : List Dates :=
  match p.val with
  | 0 =>
    [⟨9,1159,1475,203,699,false,false,false,false,true⟩,
     ⟨59,493,595,203,699,true,false,false,true,false⟩,
     ⟨133,493,595,203,699,false,false,false,true,false⟩,
     ⟨13,1159,1475,203,699,true,false,false,false,true⟩,
     ⟨126,288,384,439,535,true,false,false,true,false⟩,
     ⟨198,1458,1900,606,1154,true,false,false,true,true⟩,
     ⟨58,324,386,111,431,false,false,false,true,true⟩,
     ⟨284,324,722,410,1142,true,false,false,false,false⟩,
     ⟨97,267,1049,136,296,false,false,false,true,true⟩,
     ⟨173,515,763,238,618,true,false,false,false,false⟩,
     ⟨97,267,315,136,296,false,false,false,false,true⟩,
     ⟨87,267,1049,136,296,true,false,false,true,true⟩,
     ⟨58,324,748,111,431,false,false,false,true,true⟩,
     ⟨20,288,558,114,266,false,false,false,false,true⟩,
     ⟨8,1364,1872,49,201,false,false,false,false,false⟩,
     ⟨198,1458,1904,606,1154,true,false,false,false,true⟩]
  | 1 =>
    [⟨47,775,1163,622,1318,true,false,false,true,false⟩,
     ⟨57,351,1507,165,341,false,false,false,false,false⟩,
     ⟨145,351,1507,165,341,true,false,false,false,false⟩,
     ⟨105,499,1101,278,1110,true,false,false,true,false⟩,
     ⟨128,512,1008,344,412,false,false,false,false,true⟩,
     ⟨146,406,1140,541,925,false,false,false,true,true⟩,
     ⟨146,926,1120,541,925,true,false,false,true,true⟩,
     ⟨16,512,802,344,412,true,false,false,true,true⟩,
     ⟨125,499,1101,278,1110,false,false,false,true,false⟩,
     ⟨193,641,2101,622,1318,false,false,false,true,false⟩,
     ⟨125,499,1481,278,1110,false,false,false,true,false⟩,
     ⟨57,351,1363,165,341,false,false,false,false,false⟩,
     ⟨114,402,1120,322,766,true,false,false,true,false⟩,
     ⟨146,406,696,541,925,false,false,false,false,true⟩,
     ⟨128,512,1642,344,412,false,false,false,false,true⟩,
     ⟨146,406,702,541,925,false,false,false,false,true⟩]
  | 2 =>
    [⟨131,543,1641,155,415,false,false,false,true,false⟩,
     ⟨107,769,1919,495,1023,false,false,false,true,true⟩,
     ⟨105,401,751,706,754,true,false,false,true,false⟩,
     ⟨21,553,913,706,754,false,false,false,false,true⟩,
     ⟨12,1246,1846,74,382,false,false,false,true,true⟩,
     ⟨152,256,2062,228,384,true,false,false,false,false⟩,
     ⟨8,358,1626,74,382,false,false,false,true,true⟩,
     ⟨152,256,824,228,384,true,false,false,true,false⟩,
     ⟨105,401,747,706,754,true,false,false,false,false⟩,
     ⟨21,553,765,706,754,false,false,false,false,true⟩,
     ⟨31,769,1919,495,1023,true,false,false,true,true⟩,
     ⟨13,401,747,706,754,false,false,false,false,false⟩,
     ⟨102,304,538,654,806,false,false,false,true,true⟩,
     ⟨118,304,538,654,806,true,false,false,true,true⟩,
     ⟨118,1516,2062,654,806,false,false,false,true,true⟩,
     ⟨12,358,1626,74,382,true,false,false,true,true⟩]
  | 3 =>
    [⟨111,1261,1707,994,1150,false,false,false,true,true⟩,
     ⟨67,1261,1997,994,1150,true,false,false,false,true⟩,
     ⟨111,1261,1997,994,1150,false,false,false,false,true⟩,
     ⟨67,1261,1707,994,1150,true,false,false,true,true⟩,
     ⟨106,908,1270,580,896,true,false,false,true,false⟩,
     ⟨14,1618,1656,309,845,true,false,false,false,true⟩,
     ⟨106,908,1536,580,896,true,false,false,false,false⟩,
     ⟨160,994,1736,309,845,false,false,false,false,true⟩,
     ⟨103,1705,1997,196,228,false,false,false,true,true⟩,
     ⟨127,1705,1707,196,228,true,false,false,false,true⟩,
     ⟨103,1705,1707,196,228,false,false,false,false,true⟩,
     ⟨127,1705,1997,196,228,true,false,false,true,true⟩,
     ⟨70,1266,1662,219,1811,true,false,false,true,true⟩,
     ⟨182,1266,1662,219,1811,false,false,false,true,true⟩,
     ⟨26,920,1826,309,845,true,false,false,true,true⟩,
     ⟨32,908,1536,580,896,false,false,false,false,false⟩]
  | 4 =>
    [⟨87,1129,1427,451,627,false,false,false,true,true⟩,
     ⟨171,435,663,191,599,false,false,false,true,true⟩,
     ⟨179,621,783,293,865,true,false,false,true,true⟩,
     ⟨103,1129,1427,451,627,true,false,false,true,true⟩,
     ⟨702,808,1160,925,1401,false,false,false,true,true⟩,
     ⟨92,808,1160,140,460,true,false,false,true,false⟩,
     ⟨24,804,1160,197,229,false,false,false,true,false⟩,
     ⟨38,890,906,140,460,false,false,false,false,false⟩,
     ⟨171,1327,1853,191,599,true,false,false,false,true⟩,
     ⟨27,1429,1489,349,593,false,false,false,false,false⟩,
     ⟨111,1429,1489,349,593,true,false,false,false,false⟩,
     ⟨171,435,783,191,599,false,false,false,false,true⟩,
     ⟨24,804,920,197,229,false,false,false,true,false⟩,
     ⟨82,804,920,197,229,true,false,false,true,false⟩,
     ⟨48,754,1160,197,229,false,false,false,false,true⟩,
     ⟨82,804,1376,197,229,true,false,false,false,false⟩]
  | 5 =>
    [⟨137,449,1945,595,803,true,false,false,false,false⟩,
     ⟨81,203,205,636,900,true,false,false,false,true⟩,
     ⟨103,471,689,704,916,false,false,false,true,false⟩,
     ⟨25,1033,1105,63,715,true,false,false,true,false⟩,
     ⟨6,274,364,387,679,true,false,false,true,false⟩,
     ⟨102,1142,1216,365,961,true,false,false,true,true⟩,
     ⟨32,1148,1150,533,709,false,false,false,false,false⟩,
     ⟨56,336,1060,387,679,true,false,false,false,true⟩,
     ⟨19,2017,2089,472,600,false,false,false,false,true⟩,
     ⟨5,951,1561,472,600,true,false,false,false,false⟩,
     ⟨199,1029,1105,595,803,false,false,false,true,false⟩,
     ⟨55,2017,2089,472,600,true,false,false,false,true⟩,
     ⟨26,326,1274,365,961,true,false,false,false,true⟩,
     ⟨78,1556,1660,365,961,false,false,false,false,false⟩,
     ⟨60,1142,1212,365,961,false,false,false,false,true⟩,
     ⟨36,1148,1150,533,709,true,false,false,false,false⟩]
  | 6 =>
    [⟨69,653,911,192,1168,true,false,false,true,true⟩,
     ⟨149,871,1953,295,347,true,false,false,true,true⟩,
     ⟨39,799,1131,58,674,false,false,false,true,false⟩,
     ⟨149,871,883,295,347,true,false,false,true,true⟩,
     ⟨34,814,832,508,1236,true,false,false,true,false⟩,
     ⟨0,1088,2128,469,633,true,false,false,true,true⟩,
     ⟨4,1088,1156,469,633,false,false,false,true,true⟩,
     ⟨46,810,832,613,669,false,false,false,true,false⟩,
     ⟨7,871,883,295,347,false,false,false,true,true⟩,
     ⟨163,205,1055,1558,1602,false,false,false,true,true⟩,
     ⟨143,897,1585,295,347,true,false,false,true,true⟩,
     ⟨163,205,1699,1558,1602,false,false,false,false,true⟩,
     ⟨4,1088,1100,469,633,false,false,false,false,true⟩,
     ⟨190,830,1684,613,669,true,false,false,true,false⟩,
     ⟨60,760,1274,508,1236,true,false,false,true,false⟩,
     ⟨14,386,516,469,633,false,false,false,true,false⟩]
  | 7 =>
    [⟨91,727,739,199,339,false,false,false,false,false⟩,
     ⟨9,789,1421,199,339,true,false,false,false,true⟩,
     ⟨61,789,1421,199,339,false,false,false,false,true⟩,
     ⟨3,669,1325,49,357,true,false,false,true,true⟩,
     ⟨130,1658,1944,308,740,true,true,false,false,true⟩,
     ⟨146,944,1792,629,657,false,false,false,false,false⟩,
     ⟨6,1424,1842,308,740,false,false,false,true,true⟩,
     ⟨50,1424,1842,308,740,true,false,false,true,true⟩,
     ⟨41,587,775,285,1157,false,false,false,false,false⟩,
     ⟨3,669,1217,49,357,true,false,false,false,true⟩,
     ⟨25,1323,1923,49,357,true,false,false,false,true⟩,
     ⟨3,669,2059,49,357,true,false,false,false,true⟩,
     ⟨0,900,954,142,214,false,false,false,true,true⟩,
     ⟨48,1006,2102,215,575,false,false,false,true,true⟩,
     ⟨0,900,1870,142,214,false,false,false,true,true⟩,
     ⟨64,900,1870,142,214,true,false,false,true,true⟩]
  | 8 =>
    [⟨89,435,695,145,333,true,false,false,false,false⟩,
     ⟨181,617,739,510,770,false,false,false,false,false⟩,
     ⟨173,515,533,564,696,false,false,false,true,true⟩,
     ⟨133,493,1005,510,770,true,false,false,false,false⟩,
     ⟨20,288,558,198,226,true,false,false,false,false⟩,
     ⟨126,288,558,198,226,false,false,false,false,false⟩,
     ⟨198,1458,1904,1123,1931,false,false,false,false,false⟩,
     ⟨58,324,386,350,694,true,false,false,true,false⟩,
     ⟨185,857,859,496,872,true,false,false,false,true⟩,
     ⟨97,267,383,122,318,true,false,false,true,true⟩,
     ⟨173,515,763,564,696,false,false,false,false,true⟩,
     ⟨121,857,859,122,318,false,false,false,false,false⟩,
     ⟨198,1458,1900,1123,1931,false,false,false,true,false⟩,
     ⟨148,1458,1900,1123,1931,true,false,false,true,false⟩,
     ⟨284,324,386,350,694,false,false,false,true,false⟩,
     ⟨186,410,884,643,851,false,false,false,true,true⟩]
  | 9 =>
    [⟨57,351,1363,228,404,true,false,false,false,false⟩,
     ⟨125,499,643,442,474,true,false,false,false,false⟩,
     ⟨57,351,1483,228,404,true,false,false,true,false⟩,
     ⟨189,205,1223,442,474,false,false,false,false,false⟩,
     ⟨146,406,1140,228,920,true,false,false,true,true⟩,
     ⟨124,322,1642,1046,1534,true,false,false,false,false⟩,
     ⟨16,512,1642,56,852,false,false,false,false,false⟩,
     ⟨128,512,1642,577,861,true,false,false,false,false⟩,
     ⟨105,499,1817,442,474,false,false,false,false,false⟩,
     ⟨23,1509,1545,397,693,true,false,false,false,true⟩,
     ⟨13,1509,1545,397,693,false,false,false,false,true⟩,
     ⟨125,499,1101,442,474,true,false,false,true,false⟩,
     ⟨18,1012,1522,182,434,false,false,false,true,false⟩,
     ⟨114,402,1120,182,434,false,false,false,true,false⟩,
     ⟨146,406,442,228,920,true,false,false,false,true⟩,
     ⟨36,822,968,139,435,true,false,false,true,true⟩]
  | 10 =>
    [⟨19,317,445,422,562,false,false,false,false,true⟩,
     ⟨37,405,2023,160,884,false,false,false,false,true⟩,
     ⟨1,405,2023,160,884,true,false,false,false,true⟩,
     ⟨105,401,747,267,455,false,false,false,false,true⟩,
     ⟨90,1700,2062,179,367,false,false,false,true,true⟩,
     ⟨122,1700,2062,179,367,true,false,false,true,true⟩,
     ⟨22,384,1626,200,240,false,false,false,false,true⟩,
     ⟨994,1028,1200,1269,1765,false,false,false,false,false⟩,
     ⟨21,553,913,267,455,true,false,false,false,false⟩,
     ⟨105,401,751,267,455,false,false,false,true,true⟩,
     ⟨13,401,751,267,455,true,false,false,true,true⟩,
     ⟨105,401,421,267,455,false,false,false,true,true⟩,
     ⟨118,304,990,472,756,false,false,false,false,false⟩,
     ⟨102,304,990,472,756,true,false,false,false,false⟩,
     ⟨12,358,1626,200,240,false,false,false,true,false⟩,
     ⟨180,476,1730,200,240,false,false,false,true,true⟩]
  | 11 =>
    [⟨1,517,877,155,259,true,false,false,false,true⟩,
     ⟨111,1261,2007,155,259,true,false,false,true,true⟩,
     ⟨127,1705,1707,402,634,false,false,false,false,false⟩,
     ⟨103,1705,1997,402,634,true,false,false,true,false⟩,
     ⟨34,954,982,54,266,true,false,false,false,false⟩,
     ⟨70,1266,1662,352,404,false,false,false,true,false⟩,
     ⟨32,908,1890,121,633,true,false,false,true,true⟩,
     ⟨26,920,1856,1240,1492,false,false,false,false,true⟩,
     ⟨85,1417,1965,195,891,true,false,false,true,false⟩,
     ⟨5,937,1467,402,634,true,false,false,false,false⟩,
     ⟨55,937,1467,402,634,false,false,false,false,false⟩,
     ⟨111,1261,1707,155,259,true,false,false,true,true⟩,
     ⟨160,994,1092,1240,1492,true,false,false,true,true⟩,
     ⟨78,994,1556,1240,1492,false,false,false,false,true⟩,
     ⟨32,908,1536,121,633,true,false,false,false,true⟩,
     ⟨70,1266,1398,352,404,false,false,false,false,false⟩]
  | 12 =>
    [⟨103,1129,1753,347,623,false,false,false,false,true⟩,
     ⟨87,1129,1749,347,623,true,false,false,true,true⟩,
     ⟨103,1129,1749,347,623,false,false,false,true,true⟩,
     ⟨89,435,783,879,1671,false,false,false,false,false⟩,
     ⟨92,808,976,172,1112,false,false,false,false,false⟩,
     ⟨702,808,976,756,1356,true,false,false,false,true⟩,
     ⟨38,890,1274,172,1112,true,false,false,true,false⟩,
     ⟨178,890,1274,641,1337,false,false,false,true,false⟩,
     ⟨171,435,783,879,1671,true,false,false,false,false⟩,
     ⟨19,1319,1489,139,699,false,false,false,true,false⟩,
     ⟨541,1319,1489,628,1388,true,false,false,true,false⟩,
     ⟨87,1129,1427,347,623,true,false,false,true,true⟩,
     ⟨82,804,1604,139,619,false,false,false,false,false⟩,
     ⟨702,808,1160,756,1356,true,false,false,true,true⟩,
     ⟨82,804,1160,139,619,false,false,false,true,false⟩,
     ⟨24,804,1160,139,619,true,false,false,true,false⟩]
  | 13 =>
    [⟨67,471,931,650,974,false,false,false,true,true⟩,
     ⟨63,203,229,121,501,true,false,false,true,true⟩,
     ⟨7,449,1645,220,240,true,false,false,true,false⟩,
     ⟨63,203,1105,121,501,true,false,false,false,true⟩,
     ⟨64,1016,1606,308,608,false,false,false,false,false⟩,
     ⟨26,326,1274,90,242,false,false,false,false,false⟩,
     ⟨102,1142,1212,431,907,false,false,false,false,false⟩,
     ⟨6,274,444,308,608,false,false,false,true,false⟩,
     ⟨81,203,1105,121,501,false,false,false,false,true⟩,
     ⟨199,1029,1105,220,240,true,false,false,true,false⟩,
     ⟨81,203,229,121,501,false,false,false,true,true⟩,
     ⟨201,1969,2027,415,523,false,false,false,false,true⟩,
     ⟨102,1142,1216,431,907,false,false,false,true,false⟩,
     ⟨60,1142,1216,90,242,true,false,false,true,false⟩,
     ⟨102,1142,1298,431,907,false,false,false,true,false⟩,
     ⟨60,1142,1298,90,242,true,false,false,true,false⟩]
  | 14 =>
    [⟨111,1443,1917,940,1092,true,false,false,true,false⟩,
     ⟨39,799,851,215,275,true,false,false,false,false⟩,
     ⟨149,871,1953,485,729,false,false,false,true,true⟩,
     ⟨143,897,1511,485,729,false,false,false,true,true⟩,
     ⟨34,760,1456,975,1031,true,false,false,true,true⟩,
     ⟨48,1682,1956,250,590,false,false,false,false,true⟩,
     ⟨34,760,776,975,1031,true,false,false,true,true⟩,
     ⟨64,1364,1652,250,590,false,true,false,true,false⟩,
     ⟨163,205,285,329,581,true,false,false,true,false⟩,
     ⟨195,299,511,329,581,true,false,false,true,true⟩,
     ⟨163,205,1175,329,581,true,false,false,false,false⟩,
     ⟨195,299,1269,329,581,true,false,false,true,true⟩,
     ⟨190,830,1684,250,590,false,false,false,true,true⟩,
     ⟨4,1088,2128,132,284,true,false,false,true,false⟩,
     ⟨0,1088,1156,132,284,false,false,false,true,false⟩,
     ⟨4,1088,1156,132,284,true,false,false,true,false⟩]
  | 15 =>
    [⟨3,669,1325,10,774,false,false,false,true,true⟩,
     ⟨61,789,1257,361,1057,true,false,false,true,false⟩,
     ⟨9,789,1257,361,1057,false,false,false,true,false⟩,
     ⟨41,587,1421,791,1183,true,false,false,false,false⟩,
     ⟨48,1006,1642,208,848,true,false,false,false,false⟩,
     ⟨8,1658,1660,692,916,false,false,false,false,true⟩,
     ⟨64,900,1870,590,922,false,false,false,true,true⟩,
     ⟨6,1424,1682,8,904,true,false,false,false,false⟩,
     ⟨65,587,1979,791,1183,false,false,false,true,false⟩,
     ⟨25,1323,1923,95,1091,false,false,false,false,true⟩,
     ⟨65,587,1599,791,1183,false,false,false,false,false⟩,
     ⟨41,587,1979,791,1183,true,false,false,true,false⟩,
     ⟨64,900,1278,590,922,false,false,false,false,true⟩,
     ⟨0,900,1278,590,922,true,false,false,false,true⟩,
     ⟨146,944,1332,225,829,true,false,false,false,false⟩,
     ⟨138,900,1870,590,922,true,false,true,false,false⟩]
  | 16 =>
    [⟨105,885,1715,189,325,false,true,false,false,false⟩,
     ⟨1,1079,1805,480,624,false,false,false,true,true⟩,
     ⟨9,391,1223,1162,1226,false,false,false,false,false⟩,
     ⟨41,1731,2031,480,624,true,false,false,false,false⟩,
     ⟨60,1130,1294,272,684,false,false,false,false,true⟩,
     ⟨44,514,752,182,234,false,false,false,false,false⟩,
     ⟨30,1024,1050,139,855,false,false,false,false,false⟩,
     ⟨174,338,1458,182,234,false,false,false,false,true⟩,
     ⟨179,565,979,379,627,true,false,false,false,true⟩,
     ⟨179,351,789,379,627,false,false,false,true,true⟩,
     ⟨15,351,789,94,550,true,false,false,true,false⟩,
     ⟨15,565,979,94,550,false,false,false,false,false⟩,
     ⟨24,514,752,182,234,true,false,false,false,false⟩,
     ⟨144,1210,1212,164,472,false,false,false,false,true⟩,
     ⟨14,338,1458,182,234,true,false,false,false,true⟩,
     ⟨132,1024,1050,139,855,true,false,false,false,false⟩]
  | 17 =>
    [⟨159,1265,1839,368,388,false,false,false,true,true⟩,
     ⟨195,973,1499,371,451,false,false,false,false,false⟩,
     ⟨63,715,1209,368,388,true,false,false,true,false⟩,
     ⟨195,973,1343,371,451,false,false,false,false,false⟩,
     ⟨14,694,708,266,514,false,false,false,false,true⟩,
     ⟨92,324,666,411,823,false,false,false,false,true⟩,
     ⟨736,994,1790,889,909,false,false,false,false,true⟩,
     ⟨56,490,1138,864,1084,false,false,false,false,false⟩,
     ⟨145,215,1501,183,203,false,false,false,false,true⟩,
     ⟨63,649,1289,368,388,false,false,false,false,false⟩,
     ⟨87,1241,1895,368,388,false,false,false,true,false⟩,
     ⟨63,649,1285,368,388,false,false,false,false,false⟩,
     ⟨146,324,666,411,823,true,false,false,false,true⟩,
     ⟨54,1128,1368,864,1084,true,false,false,false,false⟩,
     ⟨52,490,1704,864,1084,true,false,false,true,false⟩,
     ⟨8,826,1368,1881,2065,true,false,false,false,true⟩]
  | 18 =>
    [⟨251,667,1213,670,890,true,false,false,false,false⟩,
     ⟨101,531,1929,1043,1199,true,false,false,false,true⟩,
     ⟨251,667,1755,670,890,true,false,false,false,false⟩,
     ⟨61,1093,1175,501,593,true,false,false,true,false⟩,
     ⟨170,920,1218,257,1169,true,false,false,false,false⟩,
     ⟨46,920,1218,121,765,false,false,false,false,true⟩,
     ⟨58,316,936,776,1412,true,false,false,true,true⟩,
     ⟨10,822,1402,422,586,false,false,false,true,false⟩,
     ⟨35,1093,1175,501,593,false,false,false,true,false⟩,
     ⟨15,667,1755,670,890,false,false,false,false,false⟩,
     ⟨35,1093,1137,501,593,false,false,false,true,false⟩,
     ⟨23,1293,2051,501,593,true,false,false,true,true⟩,
     ⟨168,262,1006,422,586,false,false,false,false,false⟩,
     ⟨46,920,1674,121,765,false,false,false,true,true⟩,
     ⟨24,1734,1920,776,1412,true,false,false,true,false⟩,
     ⟨16,316,936,776,1412,false,false,false,true,true⟩]
  | 19 =>
    [⟨99,305,887,204,320,false,false,false,true,false⟩,
     ⟨63,1059,1327,679,731,true,false,false,false,false⟩,
     ⟨103,1067,1461,679,731,false,false,false,false,false⟩,
     ⟨63,1059,1405,679,731,true,false,false,false,false⟩,
     ⟨148,952,1944,1099,1631,false,false,false,true,false⟩,
     ⟨22,952,1944,1099,1631,true,false,false,true,false⟩,
     ⟨148,952,1606,1099,1631,false,false,false,false,false⟩,
     ⟨22,952,1606,1099,1631,true,false,false,false,false⟩,
     ⟨35,1059,1405,679,731,false,false,false,false,false⟩,
     ⟨59,305,551,204,320,true,false,false,false,false⟩,
     ⟨35,1059,1327,679,731,false,false,false,false,false⟩,
     ⟨3,885,1061,13,97,false,false,false,false,true⟩,
     ⟨104,1456,2080,117,593,false,false,false,true,false⟩,
     ⟨180,284,762,756,872,false,false,false,true,false⟩,
     ⟨130,904,1468,756,872,true,false,false,false,true⟩,
     ⟨100,1456,1756,117,593,true,false,false,true,false⟩]
  | 20 =>
    [⟨89,511,609,329,481,false,false,false,true,true⟩,
     ⟨49,511,1877,329,481,true,false,false,true,true⟩,
     ⟨89,511,1877,329,481,false,false,false,true,true⟩,
     ⟨99,519,1821,150,674,false,false,false,true,false⟩,
     ⟨44,360,968,127,319,true,false,false,false,true⟩,
     ⟨100,1758,2006,635,807,false,false,false,true,true⟩,
     ⟨58,630,788,127,319,true,false,false,false,true⟩,
     ⟨14,704,968,31,635,false,false,false,true,true⟩,
     ⟨7,519,1821,48,528,true,false,false,true,true⟩,
     ⟨149,557,609,175,571,true,false,false,true,false⟩,
     ⟨7,519,531,48,528,true,false,false,false,true⟩,
     ⟨149,557,1877,175,571,true,false,false,true,false⟩,
     ⟨16,1220,1514,496,1116,true,false,false,true,false⟩,
     ⟨70,1210,2062,635,807,true,false,false,false,true⟩,
     ⟨16,1220,1278,496,1116,true,false,false,false,false⟩,
     ⟨46,630,788,127,319,false,false,false,false,true⟩]
  | 21 =>
    [⟨153,1089,2033,323,391,false,false,false,false,true⟩,
     ⟨9,925,1459,806,874,false,false,false,true,true⟩,
     ⟨115,1829,1893,314,858,true,false,false,true,true⟩,
     ⟨9,925,965,806,874,false,false,false,false,true⟩,
     ⟨70,548,1334,643,975,false,false,false,true,false⟩,
     ⟨4,548,1334,643,975,true,false,false,true,false⟩,
     ⟨70,548,1042,643,975,false,false,false,false,false⟩,
     ⟨4,548,1042,643,975,true,false,false,false,false⟩,
     ⟨63,925,965,806,874,true,false,false,false,true⟩,
     ⟨73,821,1253,1103,1267,true,false,false,true,true⟩,
     ⟨83,821,1253,1103,1267,false,false,false,true,true⟩,
     ⟨181,277,855,1103,1267,false,false,false,false,true⟩,
     ⟨16,1130,1552,207,735,true,false,false,true,false⟩,
     ⟨30,602,1340,441,633,false,false,false,true,true⟩,
     ⟨16,1130,1548,207,735,true,false,false,false,false⟩,
     ⟨30,602,1164,441,633,false,false,false,false,true⟩]
  | 22 =>
    [⟨39,691,1007,388,1240,false,false,false,false,false⟩,
     ⟨9,1035,2103,942,1034,false,false,false,false,true⟩,
     ⟨39,691,1223,388,1240,false,false,false,true,false⟩,
     ⟨9,1035,1105,942,1034,false,false,false,true,true⟩,
     ⟨264,536,1694,276,688,true,false,false,true,true⟩,
     ⟨172,1210,1798,314,478,false,false,false,true,true⟩,
     ⟨264,536,1318,276,688,true,false,false,true,true⟩,
     ⟨372,660,680,754,1050,false,false,false,true,false⟩,
     ⟨5,557,1469,452,584,true,false,false,false,false⟩,
     ⟨25,557,883,452,584,false,false,false,false,false⟩,
     ⟨55,1101,2005,69,385,true,false,false,true,false⟩,
     ⟨11,691,1007,388,1240,true,false,false,false,false⟩,
     ⟨0,518,850,314,478,false,false,false,true,true⟩,
     ⟨12,518,850,314,478,true,false,false,true,true⟩,
     ⟨164,860,1070,754,1050,false,false,false,false,false⟩,
     ⟨12,518,828,314,478,true,false,false,true,true⟩]
  | 23 =>
    [⟨181,535,1193,492,524,false,false,false,false,true⟩,
     ⟨87,323,1987,218,306,false,false,false,true,true⟩,
     ⟨181,535,1609,492,524,false,false,false,true,true⟩,
     ⟨1,1333,1955,218,306,false,false,false,false,true⟩,
     ⟨24,956,1262,101,381,false,false,false,false,true⟩,
     ⟨156,956,1996,577,1017,true,false,false,true,true⟩,
     ⟨148,804,1126,520,736,true,false,false,false,true⟩,
     ⟨46,684,1278,375,387,false,false,false,true,true⟩,
     ⟨29,493,549,299,503,false,false,false,true,true⟩,
     ⟨97,535,1609,492,524,true,false,false,true,true⟩,
     ⟨29,493,1335,299,503,false,false,false,false,true⟩,
     ⟨97,535,1193,492,524,true,false,false,false,true⟩,
     ⟨86,1316,1766,375,387,true,false,false,false,true⟩,
     ⟨156,956,1262,577,1017,true,false,false,false,true⟩,
     ⟨28,806,1118,520,736,false,false,false,false,true⟩,
     ⟨36,544,1268,520,736,false,false,false,false,true⟩]
  | 24 =>
    [⟨1,1079,1587,316,440,true,false,false,true,true⟩,
     ⟨9,391,1223,115,387,true,false,false,false,false⟩,
     ⟨1,1079,1733,316,440,true,false,false,false,true⟩,
     ⟨9,391,1093,115,387,true,false,false,false,false⟩,
     ⟨12,1630,1922,554,650,false,false,false,false,false⟩,
     ⟨14,338,440,40,472,false,false,false,false,true⟩,
     ⟨132,1024,1364,561,957,false,false,false,true,true⟩,
     ⟨60,1130,1298,554,650,true,false,false,true,true⟩,
     ⟨15,565,1501,194,582,true,false,false,true,false⟩,
     ⟨15,351,1363,194,582,false,false,false,false,false⟩,
     ⟨147,1713,2035,572,836,true,false,false,false,false⟩,
     ⟨179,565,1501,194,582,false,false,false,true,false⟩,
     ⟨14,406,572,40,472,true,false,false,true,true⟩,
     ⟨148,1210,1710,813,1233,false,false,false,true,false⟩,
     ⟨144,1210,1810,813,1233,true,false,false,true,false⟩,
     ⟨30,1024,1364,561,957,true,false,false,true,true⟩]
  | 25 =>
    [⟨177,1207,1769,218,342,false,false,false,false,false⟩,
     ⟨141,1319,1499,1122,1246,false,false,false,true,false⟩,
     ⟨177,1207,1297,218,342,false,false,false,false,false⟩,
     ⟨159,1265,1839,218,342,true,false,false,true,false⟩,
     ⟨54,1128,1368,420,756,false,false,false,false,true⟩,
     ⟨58,1128,1368,420,756,true,false,false,false,true⟩,
     ⟨56,490,1704,420,756,true,false,false,true,true⟩,
     ⟨52,490,1704,420,756,false,false,false,true,true⟩,
     ⟨11,215,837,316,504,false,false,false,true,false⟩,
     ⟨87,1241,1895,218,342,true,false,false,true,true⟩,
     ⟨183,1323,1607,316,504,true,false,false,false,false⟩,
     ⟨141,1319,1957,1122,1246,false,false,false,true,false⟩,
     ⟨92,324,448,205,517,true,false,false,true,false⟩,
     ⟨146,324,666,205,517,false,false,false,false,false⟩,
     ⟨16,720,1368,367,635,false,false,false,true,true⟩,
     ⟨22,720,1368,367,635,true,false,false,true,true⟩]
  | 26 =>
    [⟨101,531,1917,280,460,false,false,false,true,true⟩,
     ⟨125,531,859,280,460,true,false,false,true,true⟩,
     ⟨101,531,859,280,460,false,false,false,true,true⟩,
     ⟨43,1293,2051,192,588,true,false,false,true,true⟩,
     ⟨16,316,1482,34,1238,true,false,false,true,true⟩,
     ⟨168,262,322,608,876,true,false,false,true,true⟩,
     ⟨2,1734,1920,34,1238,true,false,false,true,false⟩,
     ⟨148,1520,2064,864,1716,true,false,false,false,false⟩,
     ⟨23,1293,2051,192,588,false,false,false,true,true⟩,
     ⟨251,667,1927,641,737,false,false,false,true,false⟩,
     ⟨15,667,1755,641,737,true,false,false,false,false⟩,
     ⟨35,1093,1549,192,588,true,false,false,true,false⟩,
     ⟨28,1012,1014,608,876,true,false,false,false,false⟩,
     ⟨58,316,1482,897,1609,false,false,false,true,false⟩,
     ⟨16,316,936,34,1238,true,false,false,true,true⟩,
     ⟨24,1734,1920,34,1238,false,false,false,true,false⟩]
  | 27 =>
    [⟨59,305,433,132,564,false,false,false,false,false⟩,
     ⟨103,1067,1461,635,935,true,false,false,false,false⟩,
     ⟨59,305,521,132,564,false,false,false,true,false⟩,
     ⟨103,1067,1565,635,935,true,false,false,true,false⟩,
     ⟨16,2076,2100,190,774,false,true,false,false,true⟩,
     ⟨130,904,1940,409,585,false,false,false,false,false⟩,
     ⟨22,952,1306,225,465,false,false,false,true,true⟩,
     ⟨148,952,1306,225,465,true,false,false,true,true⟩,
     ⟨109,1975,2031,456,568,true,false,false,false,false⟩,
     ⟨99,305,521,132,564,true,false,false,true,false⟩,
     ⟨39,831,1359,132,564,true,false,false,false,false⟩,
     ⟨99,305,433,132,564,true,false,false,false,false⟩,
     ⟨180,284,966,409,585,true,false,false,false,true⟩,
     ⟨130,904,1110,409,585,false,false,false,true,false⟩,
     ⟨180,284,670,409,585,true,false,false,false,true⟩,
     ⟨104,1456,1460,409,585,true,false,false,false,true⟩]
  | 28 =>
    [⟨113,1667,1791,440,760,true,false,false,false,false⟩,
     ⟨51,519,1585,574,994,false,true,false,true,false⟩,
     ⟨41,581,1877,445,809,false,false,false,false,true⟩,
     ⟨35,1165,1821,574,994,false,false,false,false,true⟩,
     ⟨70,1210,2062,288,624,false,false,false,false,false⟩,
     ⟨108,1210,2062,288,624,true,false,false,false,false⟩,
     ⟨14,704,968,879,1327,true,false,false,true,false⟩,
     ⟨142,950,1256,879,1327,true,false,false,false,false⟩,
     ⟨59,1165,1821,574,994,true,false,false,false,true⟩,
     ⟨121,557,807,255,535,true,false,false,false,false⟩,
     ⟨49,511,1877,445,809,false,false,false,true,false⟩,
     ⟨173,1667,1791,440,760,false,false,false,false,false⟩,
     ⟨168,442,1212,328,696,true,false,false,true,false⟩,
     ⟨48,1758,2006,288,624,false,false,false,true,false⟩,
     ⟨168,442,908,328,696,true,false,false,false,false⟩,
     ⟨16,1220,1744,328,696,false,false,false,true,true⟩]
  | 29 =>
    [⟨7,1089,1253,271,751,false,true,false,true,true⟩,
     ⟨153,1089,1181,271,751,true,false,false,false,true⟩,
     ⟨181,277,1077,248,536,true,false,false,true,false⟩,
     ⟨85,277,855,248,536,false,false,false,false,false⟩,
     ⟨30,602,604,289,489,true,false,false,false,true⟩,
     ⟨932,1008,1340,1341,1485,false,false,false,true,false⟩,
     ⟨4,548,1058,228,720,false,false,false,true,true⟩,
     ⟨70,548,1058,228,720,true,false,false,true,true⟩,
     ⟨181,277,1167,248,536,true,false,false,true,false⟩,
     ⟨83,821,825,248,536,true,false,false,false,false⟩,
     ⟨73,821,825,248,536,false,false,false,false,false⟩,
     ⟨63,925,965,617,853,false,false,false,false,false⟩,
     ⟨74,884,1360,845,1309,false,false,false,true,true⟩,
     ⟨68,982,1340,289,489,false,false,false,false,false⟩,
     ⟨4,548,1042,228,720,false,false,false,false,true⟩,
     ⟨68,982,1164,289,489,false,false,false,true,false⟩]
  | 30 =>
    [⟨11,691,1591,695,715,false,false,false,true,true⟩,
     ⟨1,1035,1125,335,707,false,false,false,true,false⟩,
     ⟨179,957,1031,695,715,true,false,false,false,false⟩,
     ⟨39,691,1007,695,715,true,false,false,false,true⟩,
     ⟨40,1514,1982,532,968,true,false,false,true,true⟩,
     ⟨124,268,830,442,538,false,false,false,true,false⟩,
     ⟨40,1514,1798,532,968,true,false,false,false,true⟩,
     ⟨164,860,1672,442,538,true,false,false,true,false⟩,
     ⟨25,557,1815,51,1431,true,false,false,true,false⟩,
     ⟨5,557,1393,14,282,false,false,false,true,true⟩,
     ⟨25,557,1393,51,1431,true,false,false,true,false⟩,
     ⟨39,691,1591,695,715,true,false,false,true,true⟩,
     ⟨172,1210,1798,354,778,true,false,false,true,false⟩,
     ⟨80,1210,1798,354,778,false,false,false,true,false⟩,
     ⟨372,660,1772,442,538,true,false,false,false,false⟩,
     ⟨264,536,762,377,597,false,false,false,false,true⟩]
  | _ =>
    [⟨97,535,883,141,685,false,false,false,true,false⟩,
     ⟨103,323,1475,178,1970,false,false,false,false,false⟩,
     ⟨89,1591,1609,96,472,false,false,false,false,false⟩,
     ⟨181,535,1193,579,1059,true,false,false,false,true⟩,
     ⟨156,956,1996,245,301,false,false,false,true,false⟩,
     ⟨24,956,1262,245,301,true,false,false,false,false⟩,
     ⟨156,956,1346,245,301,false,false,false,false,false⟩,
     ⟨6,1094,1174,758,846,false,false,false,false,false⟩,
     ⟨51,1959,2033,739,1031,true,true,false,false,true⟩,
     ⟨181,535,1633,579,1059,true,false,false,false,true⟩,
     ⟨97,535,1609,141,685,false,false,false,true,false⟩,
     ⟨181,535,883,579,1059,true,false,false,true,true⟩,
     ⟨36,544,732,147,535,true,false,false,true,false⟩,
     ⟨24,956,1996,245,301,true,false,false,true,false⟩,
     ⟨108,804,1126,147,535,true,false,false,false,false⟩,
     ⟨148,804,1126,1168,1188,false,false,false,false,false⟩]

def dates (p : Fin 32) (m : Mode) : Dates :=
  (choices p).getD m.index.val ⟨0,0,0,0,0,false,false,false,false,false⟩

def Writes (p : Fin 32) (m : Mode) :=
  let s := dates p m
  let f := entry p true
  let g := entry (other p) true
  s.load<s.write ∧ s.write<s.result ∧ s.result≤2128 ∧
  (m.twice=false → (f 0 s.result).c=(!(f 0 s.load).c)) ∧
  ∀ j : Fin 16,
    let a := f j s.load
    let b := f j s.write
    let c := f j s.result
    b=s.written a ∧ c=s.finish m.twice a ∧
    g j s.load=a ∧ g j s.write=b.reprogram ∧ (g j s.result).c=(!c.c) ∧
    ∀ w, f ((m.apply (take (bits j.val))).withLast w).index s.load=c

def Routes (p : Fin 32) (m : Mode) :=
  let s := dates p m
  s.load<s.before ∧ s.before<s.after ∧ s.after≤2128 ∧ ∀ a j,
    let f := observe p a j
    (f s.after).targets=(f s.before).targets.toggle (s.address (f s.load).low)

def Verified (p : Fin 32) :=
  (∀ j, Writes p (mode j)) ∧ (∀ j, Routes p (mode j))

end Rule30.ForwardBroadcast
