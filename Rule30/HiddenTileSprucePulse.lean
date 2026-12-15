import Rule30.HiddenTilePineRetain

/-! A single live input grows into the comparison bands for one
common Queue reader. The rest of the old eastern row is arbitrary. -/
namespace Rule30.HiddenTile.Spruce
open Pine (Below Band put rise)
open Fir (view)
open Turn (Prefix)

def control (t : Nat) := (0x3e077d94e2181c589bbbad5ab0af3cbca0952b46e97df15a9de856b2e805e92b0544293541dc3c20023717308a0137bbbe6b0342e538f9e0e09cb25779853aeedac48d7f1563421726fc58c281e6997d7242e6fce45950e61205aebce694d47ba058a16fa69949152e9f5dc88a657efd35a74222697bf8c2636efdcd2ececdf8ad23a194ab180062e9985df9c1a8d03b7cc3e1fbb3698e48c1f51b2692f1020bf221c4d64c9f6ca7650e4f3fa4f9db78aa956aae980e26e6e05802b91960f1fb833869989fba10d38dedf15f05f29b310d9009ba21d9395803fa5adb9dcdee5510230e4a84e : Nat).testBit t

def image (s : Bool) :=
  if s then 0xa4080e76517528d830af4f099fcc783cfc5adf535921bd4b5f1d09313
  else 0x7441b3bbe388a338c1e74cb507f92a58ae09734a20975d6c15dac7f403

def grow (u : Prefix) (t : Nat) : Nat → Prefix
  | 0 => u
  | n+1 => rise (grow u t n) (control (t+n))

def blocks (s : Bool) : Nat → Prefix
  | 0 => (1,s.toNat)
  | n+1 => match blocks s n with | (k,v) => grow (k,v) (14*n) 14

set_option exponentiation.threshold 2000 in
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
theorem checked : ∀s,887≤(blocks s 131).1 ∧
    (blocks s 131).2.testBit 0=s ∧ ((blocks s 131).2>>>655)%2^232=image s := by
  decide +kernel

def push (j : Int) : Nat → Row → Row
  | 0,y => y
  | n+1,y => push j n (put (j-↑n) (control n) y)

def Window (x : Row) (s : Bool) := Strip x 0 232 (image s)
def Input (x : Row) (j : Int) (s : Bool) (y : Row) :=
  x j=s ∧ Below x j (push j 1834 y)

variable {x y : Row} {j : Int} {n : Nat} {u : Prefix} {s : Bool}

theorem travel (h : Below x j (push j n y)) (p : Band x j u) :
    Below (run x n) (j-↑n) y ∧ Band (run x n) (j-↑n) (grow u 0 n) := by
  induction n generalizing y with
  | zero => rw [Int.natCast_zero,Int.sub_zero];exact ⟨h,p⟩
  | succ n ih =>
    rw [push] at h
    obtain ⟨b,q⟩ := ih h
    rw [run,grow,Nat.zero_add,show j-↑(n+1)=j-↑n-1 by omega]
    exact ⟨b.restore,b.grow q⟩

theorem combine (u : Prefix) (t n m : Nat) :
    grow u t (n+m)=grow (grow u t n) (t+n) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [←Nat.add_assoc,grow,ih,grow,Nat.add_assoc]

theorem grouped (s : Bool) (n : Nat) :
    blocks s n=grow (1,s.toNat) 0 (14*n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ,combine,Nat.zero_add,←ih,blocks]

theorem Input.arrival (g : Input x j s y) :
    run x 1834 (j-1834)=s ∧ Below (run x 1834) (j-1834) y ∧
      Window (view (run x 1834) (j-1179)) s := by
  have p : Band x j (1,s.toNat) := by
    intro i hi
    change i<1 at hi
    rw [show i=0 by omega,Int.natCast_zero,Int.add_zero,g.1]
    cases s <;> decide
  obtain ⟨a,b⟩ := travel g.2 p
  have z := grouped s 131
  rw [show 14*131=1834 by decide] at z
  rw [←z] at b
  obtain ⟨l,h,e⟩ := checked s
  constructor
  · have v := b 0 (by omega)
    rw [Int.natCast_zero,Int.add_zero,h] at v
    exact v
  refine ⟨a,?_⟩
  intro i hi
  rw [view,←e,Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and,Nat.testBit_shiftRight,
    show j-1179+(0+↑i)=j-↑(1834:Nat)+↑(655+i:Nat) by omega,b _ (by omega)]

end Rule30.HiddenTile.Spruce
