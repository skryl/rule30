import Rule30.CompassSentinelQuiet

/-!
At a simulated boundary, the sentinel may divide the queue
at any position. A source step consumes a data pair, with one
silent sentinel cycle first if the sentinel is at the front.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Sentinel

open Pulse (Word)
open Plan (Target)
open Seal (state consume)
open CTS (Config next)

variable (p : Target)

def Related (c : Config p.prog) (x : Config (target p).prog) :=
  ∃ j u v, c=state p j (u++v) ∧ x=state (target p) (2*j) (encode u++flag p++encode v)

def Move (c : Config p.prog) (x : Config (target p).prog) :=
  ∃ n>0, Related p (next c) (iterateSource next x n) ∧
    (∀ i<n, (iterateSource next x i).tape≠[]) ∧
    ((target p).during x n ↔ p.marked c)

theorem pop (j : Nat) (b : Bool) (u v : Word) :
    Move p (state p j ((b::u)++v))
      (state (target p) (2*j) (encode (b::u)++flag p++encode v)) := by
  rw [encode,List.cons_append,List.cons_append,List.cons_append,List.cons_append,
    List.cons_append]
  let d := encode u++flag p++encode v
  let x := state (target p) (2*j) (b::false::d)
  have one : next x=state (target p) (2*j+1)
      (false::(d++encode (Bell.emit p j b))) := by
    rw [show x=state (target p) (2*j) (b::false::d) from rfl,consume,pair,List.cons_append]
  have other : ¬(target p).marked (next x) := by
    rw [one]
    exact fun h => odd p j h.1
  have mark : (target p).marked x ↔ p.marked (state p j (b::(u++v))) := by
    simp [x,Target.marked,state,half]
  change Move _ _ x
  refine ⟨2,by decide,⟨j+1,u,v++Bell.emit p j b,by rw [consume,List.append_assoc],?_⟩,?_,?_⟩
  · rw [iterateSource,one,iterateSource,zero,iterateSource,join,
      show 2*(j+1)=2*j+1+1 by omega,←List.append_assoc]
  · intro i hi
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · simp [iterateSource,x,state]
    simp [iterateSource,one,state]
  constructor
  · rintro ⟨i,hi,g⟩
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · exact mark.mp g
    exact False.elim (other g)
  exact fun g => ⟨0,by decide,mark.mpr g⟩

theorem delay {c : Config p.prog} {x : Config (target p).prog} {k : Nat}
    (g : quiet (target p) x k) (h : Move p c (iterateSource next x k)) :
    Move p c x := by
  obtain ⟨n,pos,e,u,v⟩ := h
  refine ⟨k+n,by omega,by rw [plus];exact e,?_,?_⟩
  · intro i hi
    by_cases a : i<k
    · exact (g i a).1
    rw [←Nat.add_sub_of_le (Nat.le_of_not_gt a),plus]
    exact u _ (by omega)
  rw [←v]
  constructor
  · rintro ⟨i,hi,f⟩
    by_cases a : i<k
    · exact False.elim ((g i a).2 f)
    exact ⟨i-k,by omega,by rw [←plus,Nat.add_sub_of_le (by omega)];exact f⟩
  rintro ⟨i,hi,f⟩
  exact ⟨k+i,by omega,by rw [plus];exact f⟩

theorem stay (j : Nat) :
    Move p (state p j []) (state (target p) (2*j) (flag p)) := by
  have h := cycle p j []
  rw [List.append_nil,List.nil_append] at h
  have a := p.prog.positive
  refine ⟨2*p.prog.size,by omega,⟨j,[],[],rfl,?_⟩,fun i hi => (h.2 i hi).1,?_⟩
  · simpa [encode] using h.1
  constructor
  · rintro ⟨i,hi,m⟩
    exact False.elim ((h.2 i hi).2 m)
  simp [Target.marked,state]

theorem move {c : Config p.prog} {x : Config (target p).prog} (h : Related p c x) :
    Move p c x := by
  obtain ⟨j,u,v,rfl,rfl⟩ := h
  cases u with
  | cons b u => exact pop p j b u v
  | nil =>
    simp only [List.nil_append,encode]
    cases v with
    | nil => simp only [encode,List.append_nil];exact stay p j
    | cons b v =>
      have a := cycle p j (encode (b::v))
      apply delay p a.2
      rw [a.1]
      simpa only [encode,List.append_nil] using pop p j b v []

end Rule30.Rotor.Front.Pair.Compass.Sentinel
