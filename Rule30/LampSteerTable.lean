import Rule30.QuickLibrarySteerHeard

/-!
All 256 three-input truth tables on the autonomous steering word.
The only programmed cells lie in a twenty-site field that also contains
the three raw input pins. The rank of the truth table is its low-bit-first
encoding, with the first raw input varying fastest.
-/
namespace Rule30.LampSteer
open Quick.Seven.Library.Steer.Motor
set_option Elab.async false
set_option exponentiation.threshold 8192
set_option maxRecDepth 16000
set_option maxHeartbeats 30000000

abbrev Op := Fin 256
abbrev Input := Fin 8

def answer (g : Op) (a : Input) := g.val.testBit a.val

def frame : Nat := 0x169b1487c2fec59f8e6c7594200000bf7c5e914570c75a50164d22cbdcdc994

/-- The only table used by the initial-row compiler. -/
def program (g : Op) : Nat :=
  ((0x71780514b0014b9094b031678784b328275094b038785a84b8494b84127a184b3384b1c94b7a9440f16733057b3057e6138500570d0571a8380710f7294b8c827aa838e7827c484b2f057278272a944399786c9787f14bfb1380d84b7584b19008c005c9984ba584b1e9381d8085984b590387714f769443d8576090fbb0680c05c401382210fa90080f10f60967b78787785c9f85c838573b844209671710f061381b07832867261383080f6b078a380fb900fa99781404ba5867138675080f0800f0680f34077978670590f10057930577a07802177bd00f3b10f6a9671490f1a038e1844b080f1810f2a00f67917ad0785c8670e8675c94f52078460776a0779d8770f978de144618673b1371800f5e80f7100f268776a8670490f8f85c118482f00f188441f00f01848ca137928674b1370395c9080f2480f0115d0492409168010275304b0214b2304b0d978459385c1671414b8394b0f0584a1380804bba84b139373993401057488574505743801688576210fdf82723801b68385e8441f0579592145827208441203853801a7978ab138e81388213815978b117864138289375d84b88037098081914f1584b6f84b07944728082f0374d90f2a85c0085c5504b3690f6885c21808c5108288442980819808fe9441115c41808000641204b0b0780d82725938f393863978a000f031683705865878fe1372e0171280f4380f1200f7a9044f00f2390f53068a48441700f5a1772200f35801a41440504fbe017249212d80f0080f22024009319d078b292718137171442780f929277c93763025f2137189340b1372b1370e80f169712e808000600f00f0290f6d1441a85c1400f178442894407024c91084104f6b1370903c2d04f0706c0382400024 : Nat) >>> (20*g.val)) % 2^20

def pin (a : Input) (i j : Nat) := if a.val.testBit i then 2^j else 0

def data (g : Op) (a : Input) : Nat :=
  frame ||| (program g <<< 133) ||| pin a 0 140 ||| pin a 1 142 ||| pin a 2 143

def initial (g : Op) (a : Input) (high : Nat) := data g a ||| (high <<< 448)
def board (g : Op) (a : Input) (high : Nat) := seed 19 (initial g a high)

/-- All ordinary comparisons follow a single recurrence. -/
def scan (f : Nat → Bool) : Nat → Nat → Bool
  | 0,x => f x
  | n+1,x => !trigger x && scan f n (advance x)

def settled (b : Bool) (x : Nat) := if b then trigger x else decide (x%4=2)
def reaches (x n : Nat) (b : Bool) := scan (settled b) n x

/-- A positive main result enters a fixed branch of the return circuit. -/
def landing (b : Bool) (x : Nat) := settled b x && (!b || decide (x%128=83))

def more (x : Nat) := !x.testBit 1 && x.testBit 6
def count (x : Nat) := if x.testBit 1 then 0 else if x.testBit 6 then 7 else 1

/-- The first test concerns the actual run. The other two are single-site
diagnostics on separate copies of the row at tick 319. -/
def checks (b : Bool) (x : Nat) :=
  (more x || (x.testBit 1 == !b)) && scan (landing b) (count x) x &&
  reaches (x ^^^ 2) (if x.testBit 1 then 1 else 0) (x.testBit 1) &&
  reaches (x ^^^ 64) (if more x then 1 else if x.testBit 1 then 0 else 4) (more x)

/-- Proof witnesses for path diversity. These are absent from the row. -/
def routes (g : Op) : Nat :=
  ((0xa32baa2d74718db59a752753c561a643728b8bb1478fdc69b2ad5cddb68f9d5372ae69c3e0e37d9ce471ca9ff45d75332f6db59c96e83d6936fcd9cb2f2e7669e1b13ae97ab13b6574551b1b72b1e2e917ec47cbb13c696976eccb4ee1e86539b23a3b6d9573731be12d3a3bb1e1a51f3aecc94ea666a74e1b3b37d063e1eac69cba366b3635274f2ea553c93df59bad8b878b5b87e88d1d5d8c8f5d8dac8f5569c38be935aebce3e19d1d696e65b21dd7accacb36ed5e1dd6aa1d1df0965c554db9e94747652dd653b99ad771b1652965ecfce2659c357519e3d779b1e18baab1c7b83379cfa3d59c4b2733f0ce5c5565ed36cb3ae633a9566333d4d2aa2baa : Nat) >>> (8*g.val)) % 256

def check (g : Op) (a : Input) :=
  scan (fun x => (more x == (routes g).testBit a.val) && checks (answer g a) x) 29 (data g a)

end Rule30.LampSteer
