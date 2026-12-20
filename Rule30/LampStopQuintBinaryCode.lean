import Rule30.LampStopQuintCode

/-!
Two permutations suffice for a binary-command register. Every permutation
has a program of exactly ten input bits, with no additional instruction
for padding. Each table word runs least significant bit first.
-/
namespace Rule30.LampStop.Quint.Binary
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 30000000

def advance : Bool → State → State
  | false => pick 1 3 0 2 4
  | true => pick 3 4 1 2 0

def eval : List Bool → State → State
  | [], s => s
  | a :: v, s => eval v (advance a s)

theorem append (v w : List Bool) (s : State) :
    eval (v ++ w) s=eval w (eval v s) := by
  induction v generalizing s with
  | nil => rfl
  | cons a v ih => rw [List.cons_append,eval,eval,ih]

def unpack : Nat → Nat → List Bool
  | 0, _ => []
  | n+1, y => y.testBit 0 :: unpack n (y/2)

private def index (a b c d : State) :=
  a.val*125+b.val*25+c.val*5+d.val

private def table : Nat → Nat
  | 38 => 0x360
  | 39 => 0x070
  | 42 => 0x188
  | 44 => 0x330
  | 47 => 0x1e0
  | 48 => 0x380
  | 58 => 0x1d1
  | 59 => 0x1dc
  | 66 => 0x050
  | 69 => 0x1e4
  | 71 => 0x190
  | 73 => 0x220
  | 82 => 0x138
  | 84 => 0x2f0
  | 86 => 0x310
  | 89 => 0x3c0
  | 96 => 0x170
  | 97 => 0x1d8
  | 107 => 0x3c4
  | 108 => 0x088
  | 111 => 0x328
  | 113 => 0x0e0
  | 116 => 0x0b0
  | 117 => 0x074
  | 138 => 0x118
  | 139 => 0x2e0
  | 142 => 0x294
  | 144 => 0x288
  | 147 => 0x274
  | 148 => 0x1d0
  | 178 => 0x390
  | 179 => 0x38c
  | 190 => 0x3dc
  | 194 => 0x3d1
  | 195 => 0x3e4
  | 198 => 0x250
  | 202 => 0x3e0
  | 204 => 0x238
  | 210 => 0x270
  | 214 => 0x3b0
  | 220 => 0x394
  | 222 => 0x388
  | 227 => 0x3d8
  | 228 => 0x370
  | 235 => 0x290
  | 238 => 0x120
  | 240 => 0x348
  | 242 => 0x338
  | 258 => 0x140
  | 259 => 0x080
  | 266 => 0x3fb
  | 269 => 0x060
  | 271 => 0x300
  | 273 => 0x2c0
  | 278 => 0x230
  | 279 => 0x3a0
  | 290 => 0x280
  | 294 => 0x340
  | 295 => 0x260
  | 298 => 0x198
  | 326 => 0x2f2
  | 329 => 0x398
  | 330 => 0x23a
  | 334 => 0x2c4
  | 345 => 0x258
  | 346 => 0x228
  | 351 => 0x08a
  | 353 => 0x344
  | 355 => 0x39c
  | 358 => 0x064
  | 365 => 0x100
  | 366 => 0x0c0
  | 382 => 0x3bc
  | 384 => 0x276
  | 386 => 0x0a0
  | 389 => 0x320
  | 396 => 0x040
  | 397 => 0x162
  | 402 => 0x3cc
  | 404 => 0x3d0
  | 410 => 0x3a2
  | 414 => 0x318
  | 420 => 0x0ee
  | 422 => 0x178
  | 426 => 0x3f4
  | 429 => 0x3e8
  | 430 => 0x000
  | 434 => 0x3e6
  | 445 => 0x3e3
  | 446 => 0x3fa
  | 476 => 0x3c6
  | 477 => 0x31c
  | 480 => 0x3ec
  | 482 => 0x3f0
  | 485 => 0x3b8
  | 486 => 0x3c8
  | 507 => 0x12c
  | 508 => 0x130
  | 511 => 0x160
  | 513 => 0x298
  | 516 => 0x180
  | 517 => 0x114
  | 527 => 0x0ec
  | 528 => 0x240
  | 535 => 0x110
  | 538 => 0x1c0
  | 540 => 0x0c8
  | 542 => 0x0b8
  | 551 => 0x0b1
  | 553 => 0x0bc
  | 555 => 0x3f8
  | 558 => 0x3de
  | 565 => 0x3f6
  | 566 => 0x200
  | 576 => 0x13a
  | 577 => 0x378
  | 580 => 0x3e2
  | 582 => 0x29c
  | 585 => 0x128
  | 586 => 0x0e8
  | _ => 0

def code (f : State → State) := unpack 10 (table (index (f 0) (f 1) (f 2) (f 3)))

theorem length (f : State → State) : (code f).length=10 := by
  have m (n k : Nat) : (unpack n k).length=n := by
    induction n generalizing k with
    | zero => rfl
    | succ n ih => rw [unpack,List.length_cons,ih]
  exact m _ _

private theorem check : ∀a b c d e : State,
    a≠b → a≠c → a≠d → a≠e → b≠c → b≠d → b≠e → c≠d → c≠e → d≠e →
    ∀s : State, eval (unpack 10 (table (index a b c d))) s=pick a b c d e s := by
  decide +kernel

theorem correct (f : State → State) (h : ∀i j,f i=f j → i=j) (s : State) :
    eval (code f) s=f s := by
  have z := check (f 0) (f 1) (f 2) (f 3) (f 4)
    (mt (h _ _) (by decide)) (mt (h _ _) (by decide))
    (mt (h _ _) (by decide)) (mt (h _ _) (by decide))
    (mt (h _ _) (by decide)) (mt (h _ _) (by decide))
    (mt (h _ _) (by decide)) (mt (h _ _) (by decide))
    (mt (h _ _) (by decide)) (mt (h _ _) (by decide)) s
  rw [code,z]
  rcases (by decide : ∀i : State,i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4) s with rfl|rfl|rfl|rfl|rfl <;> rfl

end Rule30.LampStop.Quint.Binary
