import Rule30.TwoFeedbackDense

/-! All 256 guard contexts of a 19-bit western instruction run in
separate lanes of the same natural number. The checker implies the
original predicate used by the rail, for every command. -/
namespace Rule30.Two.Feedback.Control.Dense.Batch
open Packet (agree evolve)
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def copies : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,x => join 256 1 (if x.testBit 0 then ones 256 else 0) (copies n (x >>> 1))

theorem copy {j : Nat} (l : j<256) (n x i : Nat) (h : i<n) :
    bit 256 (copies n x) i j = bit 1 x i 0 := by
  induction n generalizing x i with
  | zero => omega
  | succ n ih =>
    rw [copies]
    cases i with
    | zero =>
      rw [join_left l (by decide)]
      cases u : x.testBit 0 <;> simp [bit,l,u]
    | succ i =>
      rw [join_right (by omega),Nat.succ_sub_one,ih _ _ (by omega)]
      simp [bit,Nat.testBit_shiftRight,Nat.add_comm]

-- Lane 128*a+b has one western guard bit a and eastern seven-bit word b.
def west := ones 128 <<< 128
def east : Nat := 0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa

theorem lanes : ∀a : Fin 2, ∀b : Fin 128,
    bit 256 west 0 (128*a.val+b.val)=bit 1 a.val 0 0 ∧
    ∀i : Fin 7,bit 256 east i.val (128*a.val+b.val)=bit 1 b.val i.val 0 := by
  decide +kernel

def loaded (q : Nat) := join 256 1 west (join 256 19 (copies 19 q) east)
def blank (q : Nat) := join 256 1 west (copies 26 q)

def Lane (j n x y : Nat) := ∀i,i<n → bit 256 x i j=bit 1 y i 0

theorem full (q : Nat) (a : Fin 2) (b : Fin 128) :
    Lane (128*a.val+b.val) 27 (loaded q) (join 1 1 a.val (join 1 19 q b.val)) := by
  have l : 128*a.val+b.val<256 := by omega
  have k : 0<1 := by decide
  intro i hi
  rw [loaded]
  by_cases h : i<1
  · rw [join_left l h,join_left k h,show i=0 by omega];exact (lanes a b).1
  rw [join_right (by omega : 1≤i),join_right (by omega : 1≤i)]
  by_cases r : i-1<19
  · rw [join_left l r,join_left k r];exact copy l _ _ _ r
  rw [join_right (by omega : 19≤i-1),join_right (by omega : 19≤i-1)]
  exact (lanes a b).2 ⟨_,by omega⟩

theorem empty (q : Nat) (a : Fin 2) (b : Fin 128) :
    Lane (128*a.val+b.val) 27 (blank q) (join 1 1 a.val q) := by
  have l : 128*a.val+b.val<256 := by omega
  intro i hi
  rw [blank]
  by_cases h : i<1
  · rw [join_left l h,join_left (by decide : 0<1) h,show i=0 by omega];exact (lanes a b).1
  rw [join_right (by omega : 1≤i),join_right (by omega : 1≤i)]
  exact copy l _ _ _ (by omega)

def advance (x : Nat) : Nat → Nat
  | 0 => x
  | t+1 => advance (update 256 x) t

theorem Lane.after {j n x y : Nat} (h : Lane j n x y) (m t : Nat) (r : m+2*t≤n) :
    Lane j m (advance x t) (evolve y t) := by
  induction t generalizing n x y with
  | zero => exact fun i l => h i (by omega)
  | succ t ih =>
    rw [advance,evolve]
    apply ih (n:=n-2) _ (by omega)
    intro i hi
    rw [update_bit,update_bit,h i (by omega),h (i+1) (by omega),h (i+2) (by omega)]

def verify (q : Nat) := agree (256*7) (advance (loaded q) 10) (advance (blank q) 10)

theorem sound {q : Nat} (h : verify q=true) : safe q=true := by
  rw [safe,decide_eq_true_eq]
  intro a b
  change agree 7 (evolve (join 1 1 a.val (join 1 19 q b.val)) 10)
    (evolve (join 1 1 a.val q) 10)=true
  rw [agree,beq_iff_eq]
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases l : i<7
  · have u := (full q a b).after 7 10 (by decide) i l
    have v := (empty q a b).after 7 10 (by decide) i l
    have w := congrArg (fun z => Nat.testBit z (256*i+(128*a.val+b.val))) (beq_iff_eq.mp h)
    have k : 256*i+(128*a.val+b.val)<256*7 := by omega
    simp only [Nat.testBit_and,ones_bit,decide_eq_true k,Bool.and_true] at w
    have r := u.symm.trans (w.trans v)
    simpa [bit,l] using r
  simp [l]

theorem guarded {qs : List Nat} (h : qs.all verify=true) : qs.all safe=true := by
  rw [List.all_eq_true] at h ⊢
  exact fun i r => sound (h i r)

end Rule30.Two.Feedback.Control.Dense.Batch
