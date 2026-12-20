import Rule30.Simulation

/-!
Three equally timed actions. The two nontrivial actions generate all
120 permutations of five symbols. A short fixed table pads their words
with the identity. Lean checks every injective tuple against its word.
-/
namespace Rule30.LampStop.Quint
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 30000000

abbrev State := Fin 5

inductive Act
  | hold | p | q
  deriving DecidableEq, Repr

def pick {α : Type} (a b c d e : α) : State → α
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e

def Act.apply : Act → State → State
  | .hold => id
  | .p => pick 3 0 4 1 2
  | .q => pick 0 1 3 4 2

def eval : List Act → State → State
  | [], s => s
  | a :: v, s => eval v (a.apply s)

theorem append (v w : List Act) (s : State) :
    eval (v ++ w) s=eval w (eval v s) := by
  induction v generalizing s with
  | nil => rfl
  | cons a v ih => rw [List.cons_append,eval,eval,ih]

def unpack : Nat → Nat → List Act
  | 0, _ => []
  | n+1, y => (if y%4=1 then Act.p else if y%4=2 then Act.q else Act.hold) :: unpack n (y/4)

private def index (a b c d : State) :=
  a.val*125+b.val*25+c.val*5+d.val

-- A little-endian sequence of two-bit instructions. The four images
-- determine the fifth whenever the table is used with a permutation.
private def table : Nat → Nat
  | 38 => 0x00000
  | 39 => 0x00095
  | 42 => 0x00056
  | 44 => 0x00002
  | 47 => 0x0000a
  | 48 => 0x00015
  | 58 => 0x00065
  | 59 => 0x06595
  | 66 => 0x02599
  | 69 => 0x00196
  | 71 => 0x0065a
  | 73 => 0x01955
  | 82 => 0x05665
  | 84 => 0x00265
  | 86 => 0x0265a
  | 89 => 0x09955
  | 96 => 0x0a599
  | 97 => 0x00996
  | 107 => 0x00a65
  | 108 => 0x01565
  | 111 => 0x00599
  | 113 => 0x001a5
  | 116 => 0x00696
  | 117 => 0x05596
  | 138 => 0x29665
  | 139 => 0x01a59
  | 142 => 0x01969
  | 144 => 0x01665
  | 147 => 0x09665
  | 148 => 0x09969
  | 178 => 0x00296
  | 179 => 0x01596
  | 190 => 0x00565
  | 194 => 0x00a5a
  | 195 => 0x000a5
  | 198 => 0x00199
  | 202 => 0x00556
  | 204 => 0x00016
  | 210 => 0x00005
  | 214 => 0x00595
  | 220 => 0x00155
  | 222 => 0x0005a
  | 227 => 0x00096
  | 228 => 0x01a69
  | 235 => 0x00955
  | 238 => 0x0025a
  | 240 => 0x00025
  | 242 => 0x02595
  | 258 => 0x00566
  | 259 => 0x000a6
  | 266 => 0x00029
  | 269 => 0x02995
  | 271 => 0x00159
  | 273 => 0x0029a
  | 278 => 0x00169
  | 279 => 0x09655
  | 290 => 0x05566
  | 294 => 0x00259
  | 295 => 0x00966
  | 298 => 0x01559
  | 326 => 0x00066
  | 329 => 0x01659
  | 330 => 0x00655
  | 334 => 0x0019a
  | 345 => 0x00019
  | 346 => 0x01995
  | 351 => 0x06596
  | 353 => 0x009a6
  | 355 => 0x00269
  | 358 => 0x00699
  | 365 => 0x01965
  | 366 => 0x01669
  | 382 => 0x00006
  | 384 => 0x00156
  | 386 => 0x00055
  | 389 => 0x0001a
  | 396 => 0x00001
  | 397 => 0x00195
  | 402 => 0x00665
  | 404 => 0x00969
  | 410 => 0x02966
  | 414 => 0x01996
  | 420 => 0x0665a
  | 422 => 0x00a59
  | 426 => 0x05565
  | 429 => 0x01a65
  | 430 => 0x00a69
  | 434 => 0x02699
  | 445 => 0x01599
  | 446 => 0x005a5
  | 476 => 0x00165
  | 477 => 0x09659
  | 480 => 0x02655
  | 482 => 0x00596
  | 485 => 0x00099
  | 486 => 0x05955
  | 507 => 0x00659
  | 508 => 0x00026
  | 511 => 0x00009
  | 513 => 0x00995
  | 516 => 0x00255
  | 517 => 0x0009a
  | 527 => 0x0059a
  | 528 => 0x01655
  | 535 => 0x05995
  | 538 => 0x00059
  | 540 => 0x00166
  | 542 => 0x05659
  | 551 => 0x00965
  | 553 => 0x00669
  | 555 => 0x0a655
  | 558 => 0x02596
  | 565 => 0x00299
  | 566 => 0x019a6
  | 576 => 0x01566
  | 577 => 0x001a6
  | 580 => 0x00069
  | 582 => 0x06995
  | 585 => 0x00559
  | 586 => 0x0069a
  | _ => 0

def code (f : State → State) := unpack 9 (table (index (f 0) (f 1) (f 2) (f 3)))

theorem length (f : State → State) : (code f).length=9 := by
  have m (n k : Nat) : (unpack n k).length=n := by
    induction n generalizing k with
    | zero => rfl
    | succ n ih => rw [unpack,List.length_cons,ih]
  exact m _ _

private theorem check : ∀a b c d e : State,
    a≠b → a≠c → a≠d → a≠e → b≠c → b≠d → b≠e → c≠d → c≠e → d≠e →
    ∀s : State, eval (unpack 9 (table (index a b c d))) s=pick a b c d e s := by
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

end Rule30.LampStop.Quint
