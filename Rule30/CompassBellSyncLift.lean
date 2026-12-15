import Rule30.CompassBellSyncRecord

/-!
A power-of-two translation strictly greater than the tape's end
clock preserves every relevant blank record and every colour jump.
The same record reader therefore pops digits on the translated copy.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Sync
open HeadPilot (q live)
open Ring.Peak (gap level divides covers)
open Plan (Target)
open Pulse (Word)

def base (z k : Nat) := Heads.edge z k*64

def Offset (z k r : Nat) := r=0 ∨ r=base z k

def age (p : Target) (z j : Nat) (w : Word) := launch p z j w+unit j

variable {p : Target} {s t u v z j k r : Nat} {w : Word}

theorem basePower (z k : Nat) : gap (base z k)=base z k := by
  rw [base,←Heads.increase,Heads.power]

theorem baseNext (z k : Nat) : base z (k+1)=base z k*64 := by
  rw [base,Heads.increase,base]

theorem gapShift (o : Offset z k r) (a : 0<s) (b : s≤Heads.edge z k) :
    gap (r+s)=gap s := by
  rcases o with rfl|rfl
  · rw [Nat.zero_add]
  let m := base z k
  have high : s<m := by unfold m base;omega
  have lt : level s<level m := by
    apply Nat.lt_of_not_ge
    intro e
    have f := Nat.le_of_dvd a ((divides a _).mpr e)
    change gap m≤s at f
    rw [show m=base z k from rfl,basePower] at f
    exact Nat.not_le_of_lt high f
  have d := (divides (show 0<m by omega) _).mpr lt
  have eq : level (m+s)=level s := by
    have lo : level s≤level (m+s) :=
      (divides (by omega) _).mp (Nat.dvd_add (Nat.dvd_trans
        (Nat.pow_dvd_pow 2 (Nat.le_succ _)) d) (covers a))
    apply Nat.le_antisymm _ lo
    apply Nat.le_of_not_gt
    intro e
    have f := (divides (by omega : 0<m+s) _).mpr e
    have g := (divides a _).mp ((Nat.dvd_add_iff_right d).mpr f)
    omega
  exact congrArg (fun i => 2^i) eq

theorem agePos (p : Target) (z j : Nat) (w : Word) : 0<age p z j w :=
  Nat.add_pos_right _ (positive j)

theorem ageEnd (p : Target) (z j : Nat) (w : Word) :
    age p z j w≤Heads.edge z (j+w.length) := Heads.bound ..

theorem agePop (p : Target) (z j : Nat) (b : Bool) (w : Word) :
    age p z j (b::w)+Duet.travel p j b w=age p z (j+1) w := by
  rw [age,Duet.travel,←Nat.add_assoc,(Duet.arrival p z j b w).base,age]

theorem ageWrite (p : Target) (z j : Nat) (w : Word) (b : Bool) :
    age p z j w+gain p z (j+w.length) w.isEmpty [b]=age p z j (w++[b]) := by
  rw [age,Nat.add_right_comm,added,age]

theorem endPop (j : Nat) (b : Bool) (w : Word) :
    j+(b::w).length=j+1+w.length := by rw [List.length_cons];omega

theorem endAdd (j : Nat) (w : Word) (b : Bool) :
    j+(w++[b]).length=j+w.length+1 := by rw [List.length_append,List.length_singleton];omega

theorem keep (o : Offset z k r) (a : 0<s) (b : s+t≤Heads.edge z k)
    (h : Ring.Peak.Link (live s) t u) :
    hop (live (r+s)) t u ∧
      Ring.Peak.jump (live (r+s)) t u=Ring.Peak.jump (live s) t u := by
  rw [((Ring.Peak.pair_iff a).mp h).2,advance (by omega),
    Nat.add_assoc r s t,gapShift o (by omega) b,Ring.Peak.subtract,Ring.Peak.subtract]
  exact ⟨rfl,rfl⟩

theorem lift (o : Offset z k r) (a : 0<s) {b : Option Bool} {g : Bool}
    (h : Crest.Fetch (live s) t u b g) (lim : s+u≤Heads.edge z k) :
    Read (live (r+s)) t u := by
  induction h with
  | get e c =>
    obtain ⟨d,f⟩ := keep o a (by have := e.before;omega) e
    exact .hit d (by rwa [f])
  | more e c v ih =>
    obtain ⟨d,f⟩ := keep o a (by have := e.before;have := v.forward;omega) e
    exact .more d (by rwa [f]) (ih lim)

theorem digit (b : Bool) (o : Offset z (j+(b::w).length) r) (t : Nat) :
    Read (live (r+age p z j (b::w))) 0 t ↔ t=Duet.travel p j b w := by
  have f := agePos p z j (b::w)
  have h : Read (live (r+age p z j (b::w))) 0 (Duet.travel p j b w) := by
    refine lift o f (Duet.arrival p z j b w).load ?_
    rw [agePop,endPop]
    exact ageEnd ..
  exact ⟨fun g => unique (by omega) g h,by rintro rfl;exact h⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Sync
