import Rule30.WatchHeadSplit

/-!
The original two-cell scan checks zero at every launch. On zero it
reaches the first tap belonging to the second count. Its old value
controls a neighboring XOR. The scan either stops here or continues
to the first tap of the lap count. Its write supplies the next visit.
-/
namespace Rule30.HeadSplit
open HeadContact
open Ruler (frame)

variable (e : Train)

/-- The zero word on the launch row, immediately below the source.
The first high tap is excluded. -/
def flag (k : Nat) (x : Row) := Clear x e.site (e.distance k)

theorem reach (k n : Nat) :
    Reaches (e.install n) e.site (e.distance k) ↔ low k n = 0 := by
  rw [Train.install,e.scheduled,zero_iff]
  rfl

theorem flag_iff (k n : Nat) : flag e k (e.install n) ↔ low k n = 0 := by
  rw [flag,←reach,Train.install,reaches_iff (e.pulse _)]

theorem active (k n : Nat) (z : low k n=0) : e.Armed k (e.install n) := by
  rw [Train.install,at_zero k n z]
  exact e.armed _ _

theorem first (k n : Nat) (z : low k n=0) :
    let x := e.install n
    x (e.ray k) = (!direction k n) ∧
    probe x e.site (e.distance k) = (!direction k n) ∧
    write x e.site (e.distance k) = direction k n ∧
    probe (e.install (n+size k)) e.site (e.distance k) = write x e.site (e.distance k) := by
  dsimp only
  have h := active e k n z
  have v : e.install n (e.ray k) = (!direction k n) := by
    rw [Train.install,at_zero k n z,size,e.value,direction,←parity]
    rfl
  have b := (e.reuse h.reaches).2.1
  rw [show e.install (n+size k)=e.phase (n+1+2^k) by
        rw [Train.install,show n+size k+1=n+1+2^k by unfold size;omega]]
  exact ⟨v,h.read.trans v,by change frame (e.install n) (e.duration k) (e.ray k)=_;rw [h.cross,v,Bool.not_not],b⟩

theorem stop (k n : Nat) :
    Stops (e.install n) e.site (e.distance k) ↔ low k n=0 ∧ direction k n=false := by
  rw [Stops,reach]
  exact and_congr_right fun z => by rw [(first e k n z).2.1,Bool.not_eq_true']

theorem deep (k n : Nat) :
    Reaches (e.install n) e.site (e.distance (k+1)) ↔
      low k n=0 ∧ direction k n=true := by
  constructor
  · intro h
    have le := e.increasing (Nat.lt_succ_self k)
    have z := (reach e k n).1 (fun j a b => h j a (Nat.lt_trans b le))
    have b := h _ (Nat.lt_of_le_of_lt (Nat.zero_le _) (e.bounds k).1) le
    rw [(first e k n z).2.1] at b
    exact ⟨z,by simpa using b⟩
  rintro ⟨z,d⟩
  rw [Train.install,e.scheduled,at_zero k n z,Nat.pow_succ]
  have m : high k n%2=1 := of_decide_eq_true d
  exact ⟨(high k n+1)/2,by
    rw [Nat.mul_assoc,show 2*((high k n+1)/2)=high k n+1 by omega]
    rfl⟩

theorem second (k n : Nat) (z : low k n=0) (d : direction k n=true) :
    let x := e.install n
    let i := e.distance (k+1)
    probe x e.site i = (!odd (laps k n)) ∧
    write x e.site i = odd (laps k n) ∧
    probe (e.install (n+size (k+1))) e.site i = write x e.site i := by
  have z' := (reach e (k+1) n).1 ((deep e k n).2 ⟨z,d⟩)
  have v : laps k n = high (k+1) n := by
    rw [laps,high,high,size,size,Nat.pow_succ,Nat.div_div_eq_div_mul]
  rw [v]
  exact (first e (k+1) n z').2

/-- When the high tap is reached, the very first tick of that launch
toggles the adjacent ray iff the tap starts high. The target can hold
either value. No assumption at all is imposed below the tap. -/
theorem gate {k : Nat} (pos : 0<k) {x : Row} (h : e.Armed k x) :
    frame x 1 (e.ray k-1) = (x (e.ray k-1) ^^ x (e.ray k)) := by
  have f : x (e.ray k+1) = false :=
    h.gap _ (by unfold Train.ray;omega) (by have := (e.bounds k).1;unfold Train.ray;omega)
  rw [Ruler.frame,run,run,Rule30.step,Int.natCast_one,Int.sub_add_cancel,localRule,f,Bool.or_false]

theorem action {k : Nat} (pos : 0<k) (n : Nat) (z : low k n=0) :
    let x := e.install n
    let i := e.ray k-1
    frame x 1 i = (x i ^^ !direction k n) := by
  dsimp only
  rw [gate e pos (active e k n z),(first e k n z).1]

theorem next_action {k : Nat} (pos : 0<k) (n : Nat) (z : low k n=0) :
    let y := e.install (n+size k)
    let i := e.ray k-1
    frame y 1 i = (y i ^^ write (e.install n) e.site (e.distance k)) := by
  have t := action e pos (n+size k) ((later k n).1.trans z)
  rw [(reverse k n).2,Bool.not_not] at t
  rw [(first e k n z).2.2.1]
  exact t

end Rule30.HeadSplit
