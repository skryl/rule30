import Rule30.QuickStopTable
import Rule30.WatchedEncoding

/-! The single cycle takes eleven ordinary steps and places no
restriction on cells beyond the protected prefix. Its input is
part of the western half of the starting row. -/
namespace Rule30.Quick.Stop
open Decade (Rail packed pull rewind)

def low (x : Row) := Watched.pack (List.ofFn (fun j : Fin 36 => x (1+↑j.val)))

theorem low_bit (x : Row) {i : Nat} (h : i<36) :
    (low x).testBit i=x (1+↑i) := by
  rw [low,Watched.pack_bit,List.getElem?_eq_getElem (by rw [List.length_ofFn];exact h),
    List.getElem_ofFn]
  rfl

def Ready (r : Rail) (s : Box) (x : Row) :=
  (∀ j : Nat,x (-↑j)=r j) ∧ s.Holds (low x)

theorem pack {x : Nat} {s : Box} (r : Rail) (l : s.width≤36) (h : s.Holds x) :
    Ready r s (packed r x) := by
  refine ⟨Decade.west r x,?_⟩
  obtain ⟨i,e⟩ := h
  refine ⟨i,?_⟩
  rw [←e]
  apply Twenty.equal_mod
  intro j v
  rw [low_bit _ (by omega),Decade.east]

variable {r : Rail} {x : Row} {s d : Box}

theorem Ready.before (h : Ready r s x) (i : Int) (e : i≤36) : x i=packed r (low x) i := by
  by_cases a : i≤0
  · obtain ⟨j,rfl⟩ : ∃ j : Nat,i= -↑j := ⟨(-i).toNat,by omega⟩
    rw [h.1,Decade.west]
  obtain ⟨j,rfl⟩ : ∃ j : Nat,i=1+↑j := ⟨(i-1).toNat,by omega⟩
  rw [Decade.east,low_bit _ (by omega)]

theorem Ready.tick {q : Decade.Pair} {route : Nat} (h : Ready (pull r q) s x)
    (p : Pass q s d route) (a : d.width≤35) : Ready r d (step x) := by
  have v := advance h.2 p
  have e (i : Int) (g : i≤35) :
      step x i=packed r (Watched.tick q.1 (low x)) i := by
    rw [←Decade.one _ _ _ v.1,step,step,h.before _ (by omega),h.before i (by omega),
      h.before (i+1) (by omega)]
  refine ⟨fun j => by rw [e _ (by omega),Decade.west],?_⟩
  obtain ⟨i,f⟩ := v.2
  refine ⟨i,?_⟩
  rw [←f]
  apply Twenty.equal_mod
  intro j l
  rw [low_bit _ (by omega),e _ (by omega),Decade.east]

abbrev State (r : Rail) (m : Bool) := Ready r (state m)

def feed (b : Bool) (r : Rail) := rewind r (drive b) 0 11

def Shows (m b : Bool) (x : Row) :=
  ∀ t<11,run x t 0=(drive b t).1 ∧
    ∀ i<3,known m t i → run x t (1+↑(i:Nat))=(trace m b i).testBit t

theorem execute {m b : Bool} (h : State (feed b r) m x) :
    State r (m || b) (run x 11) ∧ Shows m b x := by
  have v (t : Nat) (e : t≤11) :
      Ready (rewind r (drive b) t (11-t)) (layer m b t) (run x t) := by
    induction t with
    | zero => cases m <;> cases b <;> exact h
    | succ t ih =>
      have a := ih (by omega)
      rw [show 11-t=11-(t+1)+1 by omega,rewind] at a
      exact a.tick (checked m b ⟨_,e⟩)
        ((show ∀ v w : Bool, ∀ t : Fin 11,
          (layer v w (t.val+1)).width≤35 by decide +kernel) m b ⟨t,e⟩)
  refine ⟨?_,?_⟩
  · cases m <;> cases b <;> exact v 11 (by omega)
  intro t l
  have a := v t (by omega)
  constructor
  · have y := a.1 0
    rw [show 11-t=11-(t+1)+1 by omega,rewind,Decade.head] at y
    exact y
  intro i e k
  obtain ⟨j,f⟩ := a.2
  have g : 3≤(layer m b t).width := (checked m b ⟨t,l⟩).1
  rw [←low_bit (run x t) (i:=i) (by omega),Agree.truncate _ (layer m b t).width i (by omega),f]
  exact columns m b ⟨_,l⟩ j ⟨i,e⟩ k

end Rule30.Quick.Stop
