import Rule30.DoublePortSignedWord

/-!
Exact signed decoding on the live moving row. A single parameter
bounds the width of the current finite patch. Any overestimate works.
The reader extracts the program, the two aligned amounts and the
age from the cells. The patch bound only determines search limits
and how many doubling passes give a unique nonnegative age.
-/
namespace Rule30.Double.Depth.Signed
open Ruler Rotor.Front.Pair.Compass
open Switch (Strip)
open Bell.Port (Lane)
open Mask (Table)

def bits (m : Table) (s : State) := payload m (anchor m s)
def program (m : Table) (s : State) := controller m (low m s)
def base (m : Table) (s : State) := record (program m s) (bits m s)
def master (m : Table) (s : State) := (base m s).x
def install (m : Table) (s : State) := frame (master m s) (64*back m s)

/-- How many lower rays are included in the current patch. -/
def Covers (x : Row) (n : Nat) := ∀ i< -(↑n:Int), x i=false

def precision (n : Nat) := (n/8192).log2+1

def epoch (x : Row) (n : Nat) : Int :=
  let d := 64*wait x
  let u := align (frame x d) (budget n) 4096 (precision n)
  (-↑((d+u)/64))%↑(64*2^(precision n):Nat)

def decode (x : Row) (n : Nat) : Table × State :=
  let a := parse (scan (frame x (64*wait x)) n)
  (a.1,Mask.atTime a.1 a.2 (epoch x n))

private theorem deep (c : Lane) (v : List Bool) : (c.write v).a≤c.a-↑v.length := by
  induction v generalizing c with
  | nil => simp [Lane.write]
  | cons b v ih =>
    rw [Lane.write,List.length_cons]
    have := (c.put_range b).2
    have := ih (c.put b)
    omega

variable (m : Table) (s : State)

theorem initial : Strip (master m s) 0 (Wide.code m (start (low m s))) := by
  intro i
  have a := recorded (program m s) (bits m s) (0+↑i) (by change (0:Int)≤0+↑i;omega)
  exact a.trans (by simp [program,controller])

theorem launches (q : Nat) :
    Strip (frame (install m s) (64*q)) 0 (Wide.code m (Mask.atTime m s q)) := by
  have h := initial m s
  rw [anchor_code] at h
  have e := h.after (64*(back m s+q))
  rw [Wide.code_steps,← Mask.atTime_nat,Int.natCast_add,← Mask.atTime_add,forward,
    Nat.mul_add,add] at e
  exact e

theorem edge : Center.Edge (master m s) (base m s).a :=
  ⟨((program m s).write (bits m s)).put_bit true,
    (((ready m (low m s)).write (bits m s)).put true).2.2⟩

theorem edge_later (t : Nat) :
    Center.Edge (frame (master m s) t) ((base m s).a-2*t) := by
  have g := (edge m s).after t
  exact ⟨by rw [frame,show (base m s).a-2*↑t+↑t=(base m s).a-↑t by omega];exact g.1,
    fun i hi => g.2 _ (by omega)⟩

theorem fits {n q : Nat} (h : Covers (frame (master m s) (64*q)) n) :
    (bits m s).length≤n ∧ q<64*2^precision n := by
  have lim : -(↑n:Int)≤(base m s).a-2*↑(64*q:Nat) := by
    apply Int.le_of_not_gt
    intro l
    exact Bool.noConfusion ((edge_later m s (64*q)).1.symm.trans (h _ l))
  have a := deep (program m s) (bits m s)
  have b := ((program m s).write (bits m s)).put_range true
  have z : (program m s).a=0 := rfl
  unfold base record at lim
  have t : n/8192<2^precision n := Nat.lt_log2_self
  constructor <;> omega

theorem extent (q : Nat) :
    Covers (frame (install m s) (64*q)) (budget (bits m s).length+128*(back m s+q)) := by
  have l := (program m s).write_range (bits m s)
  have b := ((program m s).write (bits m s)).put_range true
  have z : (program m s).a=0 := rfl
  rw [install,← add]
  intro i hi
  apply (edge_later m s _).2 i
  unfold base record
  unfold budget at hi
  omega

theorem right (q : Nat) : ∀ i>(29:Int), frame (install m s) (64*q) i=false := by
  intro i l
  obtain ⟨n,rfl⟩ : ∃ n : Nat, i=0+(n:Int) := ⟨i.toNat,by omega⟩
  rw [launches]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Wide.lead ..).2
    (Nat.pow_le_pow_right (by decide : 0<2) (by omega)))

private theorem epoch_eq (q u k : Nat) (short : q<64*2^k)
    (d : 4096*2^k ∣ 64*q+u) :
    (-↑(u/64:Nat):Int)%↑(64*2^k:Nat)=q := by
  obtain ⟨b,e⟩ := d
  have v : -(↑(u/64:Nat):Int)=↑q+↑(64*2^k:Nat)*(-↑b) := by
    rw [Int.mul_neg,← Int.natCast_mul,Nat.mul_assoc]
    rw [Nat.mul_assoc] at e
    omega
  rw [v,Int.add_mul_emod_self_left,Int.emod_eq_of_lt (by omega) (by omega)]

theorem read {n q : Nat} (h : Covers (frame (master m s) (64*q)) n) :
    decode (frame (master m s) (64*q)) n=(m,Mask.atTime m (anchor m s) q) := by
  obtain ⟨size,short⟩ := fits m s h
  let d := 64*wait (frame (master m s) (64*q))
  let t := 64*q+d
  have a : 4096 ∣ t := wait_dvd _ _ (initial m s) q
  have e : scan (frame (master m s) t) n=bits m s :=
    scan_record (ready m (low m s)) rfl rfl _ size a
  have u : Meter (master m s) (budget n) :=
    meter (ready m (low m s)) rfl rfl _ size
  have b := aligned u (by decide : 0<4096) (Nat.dvd_refl _) t (precision n) a
  unfold t at b
  rw [Nat.add_assoc] at b
  have v : epoch (frame (master m s) (64*q)) n=q := by
    rw [epoch,← add]
    exact epoch_eq q _ _ short b
  have r : parse (bits m s)=(m,anchor m s) :=
    parse_payload m _ (anchor_ok m s).1 (anchor_ok m s).2
  rw [decode,← add,e,r,v]

theorem recover (q : Nat) {n : Nat}
    (h : Covers (frame (install m s) (64*q)) n) :
    decode (frame (install m s) (64*q)) n=(m,Mask.atTime m s q) := by
  rw [install,← add,← Nat.mul_add] at h ⊢
  rw [read m s h,Int.natCast_add,← Mask.atTime_add,forward]

end Rule30.Double.Depth.Signed
