import Rule30.CompassBellCrestTempoFieldCarryRecurReplay
import Rule30.CompassBellCrestTempoFieldCarryRecurTagGrow

/-! The input family has arbitrary equal-length first-report dates.
A change to either real raw head can suppress or create the only
report. Changing both restores the ordinary verdict. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Recur.Tag
open Pulse (Word)

def family (n q : Nat) (b : Bool) := List.replicate n true++(false::b::z q)

theorem size (n q : Nat) (b : Bool) : (family n q b).length=n+q+2 := by
  simp [family,z,Nat.add_assoc]

theorem inputBit (n q : Nat) (b : Bool) (i : Nat) :
    menu (family n q b) i=(if i<n then true else if i=n+1 then b else false) := by
  rw [menu,head,List.head?_drop,family]
  by_cases l : i<n
  · rw [List.getElem?_append_left (by simp [l]),List.getElem?_replicate,if_pos l,if_pos l]
    rfl
  rw [if_neg l,List.getElem?_append_right (by simp;omega),List.length_replicate]
  rcases Nat.eq_or_lt_of_le (Nat.not_lt.mp l) with p | p
  · rw [←p,Nat.sub_self,if_neg (by omega)];rfl
  by_cases g : i=n+1
  · rw [g,if_pos rfl,show n+1-n=1 by omega];rfl
  rw [if_neg g,show i-n=(i-n-2)+1+1 by omega,List.getElem?_cons_succ,
    List.getElem?_cons_succ,z,List.getElem?_replicate]
  split <;> rfl

theorem initialRun (n q : Nat) (b : Bool) (i : Nat) (h : i≤n) :
    current (family n q b) i=false ∧ date (family n q b) i=begin (family n q b)+32*i := by
  induction i with
  | zero => exact ⟨rfl,by rw [date];omega⟩
  | succ i ih =>
    obtain ⟨u,t⟩ := ih (by omega)
    unfold current at u ⊢
    rw [state,u,date,t,inputBit,if_pos (by omega),show (piece true).length=32 by rfl]
    exact ⟨rfl,by omega⟩

theorem switch (n q : Nat) (b : Bool) :
    current (family n q b) (n+1)=true ∧
    date (family n q b) (n+1)=begin (family n q b)+32*n+16 := by
  obtain ⟨u,t⟩ := initialRun n q b n (Nat.le_refl _)
  unfold current at u ⊢
  rw [state,u,date,t,inputBit,if_neg (by omega),if_neg (by omega)]
  exact ⟨rfl,rfl⟩

theorem exactMark (n q : Nat) (b : Bool) (t : Nat) :
    target.marked (go (start (family n q b)) t) ↔
      b=true ∧ t=96*(n+q+2)+72+32*n+17 := by
  have p := switch n q b
  have d : date (family n q b) (n+1)+1=96*(n+q+2)+72+32*n+17 := by
    rw [p.2,begin,first,second,size];omega
  constructor
  · intro h
    obtain ⟨k,rfl⟩ := active _ _ h
    have v := (atOne _ _).mp h
    rw [inputBit] at v
    by_cases a : n+1=k
    · subst k
      rw [p.1,if_neg (by omega),if_pos rfl] at v
      exact ⟨v,d⟩
    rw [if_neg (Ne.symm a)] at v
    by_cases l : k<n
    · rw [(initialRun n q b k (by omega)).1] at v;contradiction
    rw [if_neg l,Bool.and_false] at v;contradiction
  rintro ⟨g,h⟩
  rw [h,←d,atOne,p.1,inputBit,if_neg (by omega),if_pos rfl,g]
  rfl

theorem signalAt (n q : Nat) (b e f : Bool) (i : Nat) :
    let w := family n q b
    let a := amended (emits (menu w) false) (n+1) e f
    (a i=true ∧ a (i+1)=true) ↔ (i=n ∧ flip b e f=true) := by
  let w := family n q b
  dsimp only [amended,emits]
  change ((if i<n+1 then current w (i+1) else flip (current w (i+1)) e f)=true ∧
    (if i+1<n+1 then current w (i+1+1) else flip (current w (i+1+1)) e f)=true) ↔ _
  by_cases l : i<n
  · rw [if_pos (by omega),(initialRun n q b (i+1) (by omega)).1]
    simp [show i≠n by omega]
  by_cases h : i=n
  · subst i
    have k : current w (n+1+1)=b := by
      change result (current w (n+1)) (menu w (n+1))=_
      unfold w
      rw [(switch n q b).1,inputBit,if_neg (by omega),if_pos rfl]
      cases b <;> rfl
    rw [if_pos (by omega),if_neg (by omega),k]
    unfold w
    rw [(switch n q b).1]
    simp
  rw [if_neg (by omega),if_neg (by omega)]
  have m : current w (i+1+1)=(!current w (i+1)) :=
    by
      change result (current w (i+1)) (menu w (i+1))=_
      unfold w
      rw [inputBit,if_neg (by omega),if_neg (by omega)]
      simp [result]
  rw [m]
  cases current w (i+1) <;> cases e <;> cases f <;> simp [flip,h]

theorem diagnostic (n q : Nat) (b e f : Bool) (t : Nat) :
    let w := family n q b
    signal (trace (seed w) (n+1) e f) t ↔ t=anchor n+45 ∧ flip b e f=true := by
  dsimp only
  rw [seed,(edited _ _ _ _).pair]
  simp only [signalAt]
  constructor
  · rintro ⟨i,u,rfl,h⟩;exact ⟨u,h⟩
  rintro ⟨u,h⟩
  exact ⟨n,u,rfl,h⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Recur.Tag
