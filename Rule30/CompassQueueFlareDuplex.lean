import Rule30.CompassQueueFlareDuplexRead

/-!
The fixed detector sees every tick of site two. Its first two
successive lows date the first empty state. The head and panel
observation schedules are irrelevant to this detector.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Duplex
open Mill (trace First double)
open Mill.Socket (Hit Quiet clock)
set_option Elab.async false

variable {a b : Bool} {i j r t : Nat}

theorem quiet : Quiet (trace (board true true) 2) := by
  rw [neutral];exact Mill.Socket.neutral

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem signals : ∀ a b : Bool,(a && b)=false →
    let T := stamp (endStep a)
    T≤94 ∧ 1≤T ∧ clock T=true ∧ clock (T-1)=false ∧ raw a b T 2=false ∧
    ∀ t : Fin 94,t.val<T → raw a b t.val 2=clock t.val := by
  decide +kernel

theorem alarm (e : (a && b)=false) : Hit (trace (board a b) 2) (stamp (endStep a)) := by
  obtain ⟨u,l,v,w,q,h⟩ := signals a b e
  refine ⟨?_,?_,v,l,w⟩
  · intro t g
    rw [trace,sample _ _ (by omega) (by decide) (by decide)]
    exact h ⟨t,by omega⟩ g
  rw [trace,sample _ _ u (by decide) (by decide),q]

theorem first (e : (a && b)=false) :
    First (double (trace (board a b) 2)) (stamp (endStep a)) := (alarm e).first

theorem timed (e : (a && b)=false) :
    ∀ j,CTS.halted (source a b j) ↔
      ∃ t≤stamp j,double (trace (board a b) 2) t := by
  intro j
  rw [halted]
  constructor
  · rintro ⟨_,l⟩
    exact ⟨_,by rcases Nat.eq_or_lt_of_le l with u|u
                · rw [u];exact Nat.le_refl _
                exact Nat.le_of_lt (increasing u),(first e).1⟩
  rintro ⟨t,l,h⟩
  refine ⟨e,?_⟩
  by_cases g : j<endStep a
  · exact False.elim ((first e).2 t (Nat.lt_of_le_of_lt l (increasing g)) h)
  omega

theorem byStep (a b : Bool) (j : Nat) :
    CTS.halted (source a b j) ↔ ∃ t≤stamp j,double (trace (board a b) 2) t := by
  by_cases e : (a && b)=false
  · exact timed e j
  have g : a=true ∧ b=true := by simpa using e
  obtain ⟨rfl,rfl⟩ := g
  exact iff_of_false (productive j) (fun ⟨t,_,h⟩ => quiet.absent t h)

theorem correct (a b : Bool) :
    Halts CTS.next CTS.halted (initial a b) ↔ ∃ t,double (trace (code.row (tape a b)) 2) t := by
  rw [encoded]
  constructor
  · rintro ⟨j,g⟩
    obtain ⟨t,_,e⟩ := (byStep a b j).mp g
    exact ⟨t,e⟩
  rintro ⟨t,g⟩
  by_cases e : (a && b)=false
  · exact ⟨endStep a,(exhausted e).2.1⟩
  have u : a=true ∧ b=true := by simpa using e
  obtain ⟨rfl,rfl⟩ := u
  exact False.elim (quiet.absent _ g)

theorem early (b : Bool) :
    First (double (trace (board false b) 2)) 50 := first (a:=false) (b:=b) rfl

theorem late : First (double (trace (board true false) 2)) 94 := first (a:=true) (b:=false) rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Duplex
