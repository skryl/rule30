import Rule30.ForwardLoomRelayProbeScript
import Rule30.CompassQueueFlareCoupleRun

/-! An upper bound on the first mark. If two whole passes and
four further steps are clear, no later mark can occur either. -/
namespace Rule30.ForwardLoom.RelayAll.Probe
open Rotor.Front.Pair.Compass.Queue.Flare
open Relay (program target)

def Clear (p : Phase) (w : Word) (n : Nat) :=
  ∀ i<n, ¬target.marked (iterateSource CTS.next (cfg p w) i)

theorem Clear.shorter {p : Phase} {w : Word} {n m : Nat}
    (h : Clear p w n) (e : m≤n) : Clear p w m := fun i l => h i (by omega)

theorem Clear.pop (p : Phase) (b : Bool) (w : Word) (n : Nat) :
    Clear p (b::w) (n+1) →
      ¬(p=1 ∧ b=true) ∧ Clear (p+1) (w++target.emit p b) n := by
  intro h
  have step : CTS.next (cfg p (b::w))=cfg (p+1) (w++target.emit p b) := by
    cases b <;> simp [cfg,CTS.next,Plan.Target.emit] <;> first | rfl | exact ⟨rfl,rfl⟩
  refine ⟨fun e => h 0 (by omega) ⟨e.1,by rw [e.2];rfl⟩,?_⟩
  rw [Clear,←step]
  exact fun i l => h (i+1) (by omega)

theorem Clear.sweep (p : Phase) (w z : Word) (n : Nat)
    (h : Clear p (w++z) (w.length+n)) :
    direct p w=false ∧ Clear (phase p w) (z++unpack (writes p w)) n := by
  induction w generalizing p z with
  | nil =>
    have e : phase p []=p := by apply Fin.ext;dsimp [phase];omega
    simpa [direct,e,writes,unpack] using h
  | cons b w ih =>
    rw [List.cons_append,List.length_cons,Nat.succ_add] at h
    obtain ⟨a,g⟩ := pop _ _ _ _ h
    rw [List.append_assoc] at g
    obtain ⟨u,v⟩ := ih _ _ g
    rw [direct,u,move,writes]
    cases b <;> simp [output,show target.emit p false=[] from rfl,unpack,List.append_assoc] at a v ⊢
    · exact v
    exact ⟨a,v⟩

theorem Clear.tokenStep (q b : Bool) (w : Word) (n : Nat) :
    Clear (slot q) (token b++w) ((token b).length+n) →
      b=q ∧ Clear (slot (!q)) (w++token b) n := by
  cases b
  · rw [show (token false).length+n=n+1 by simp [token];omega]
    intro h
    obtain ⟨a,g⟩ := pop _ true w _ h
    cases q
    · exact ⟨rfl,g⟩
    exact False.elim (a ⟨rfl,rfl⟩)
  rw [show (token true).length+n=n+1+1 by simp [token];omega]
  intro h
  have g := (pop _ false (true::w) _ h).2
  rw [show target.emit (slot q) false=[] from rfl,List.append_nil] at g
  obtain ⟨a,v⟩ := pop _ _ _ _ g
  cases q
  · exact False.elim (a ⟨rfl,rfl⟩)
  exact ⟨rfl,v⟩

theorem Clear.tokens (q : Bool) (w z : Word) (n : Nat)
    (h : Clear (slot q) (unpack w++z) ((unpack w).length+n)) :
    ∃ r,value q w=tag r ∧ Clear (slot r) (z++unpack w) n := by
  induction w generalizing q z with
  | nil =>
    refine ⟨q,rfl,?_⟩
    simpa [unpack] using h
  | cons b w ih =>
    rw [show unpack (b::w)=token b++unpack w from rfl,List.append_assoc,List.length_append,
      Nat.add_assoc] at h
    obtain ⟨rfl,g⟩ := tokenStep _ _ _ _ h
    rw [List.append_assoc] at g
    rw [RelayAll.paired,show unpack (b::w)=token b++unpack w from rfl,←List.append_assoc]
    exact ih _ _ g

theorem Clear.stable (q : Bool) (w : Word)
    (h : Clear (slot q) (unpack w) ((unpack w).length+2)) : ¬Reach (slot q) (unpack w) := by
  obtain ⟨r,e,a⟩ := tokens q w [] 2 (by simpa using h)
  apply quiet
  cases w with
  | nil => rfl
  | cons b w =>
    rw [List.nil_append,show unpack (b::w)=token b++unpack w from rfl] at a
    have f : (token b).length+0≤2 := by cases b <;> decide
    have z := (tokenStep r b (unpack w) 0 (a.shorter f)).1
    by_cases d : b=q
    · rw [e,←z,d]
    rw [Bool.eq_not_of_ne d,wrong] at e
    cases r <;> cases e

theorem Clear.last (p : Phase) (w : Word)
    (h : Clear p (unpack w) ((unpack w).length+4)) : ¬Reach p (unpack w) := by
  rcases phases p with rfl|rfl|rfl
  · exact stable false w (h.shorter (by omega))
  · exact stable true w (h.shorter (by omega))
  cases w with
  | nil => exact empty _
  | cons b w =>
    rw [show unpack (b::w)=token b++unpack w from rfl,List.length_append,Nat.add_assoc] at h
    have g : Clear (slot b) (unpack w++token (!b)) ((unpack w).length+4) := by
      cases b
      · rw [show (token false).length+((unpack w).length+4)=(unpack w).length+4+1 by
          simp [token];omega] at h
        exact (pop _ true (unpack w) _ h).2
      rw [show (token true).length+((unpack w).length+4)=(unpack w).length+4+1+1 by
        simp [token];omega] at h
      have f := (pop _ false (true::unpack w) _ h).2
      rw [show target.emit (2:Phase) false=[] from rfl,List.append_nil] at f
      exact (pop _ _ _ _ f).2
    rw [show unpack (b::w)=token b++unpack w from rfl,single]
    have e : unpack w++token (!b)=unpack (w++[!b]) := by simp [unpack]
    rw [e] at g
    have r := stable b (w++[!b]) (g.shorter (by
      rw [←e,List.length_append]
      cases b <;> simp [token] <;> omega))
    rw [←e] at r
    cases b <;> simp [slot] at r ⊢ <;> exact r

end Rule30.ForwardLoom.RelayAll.Probe
