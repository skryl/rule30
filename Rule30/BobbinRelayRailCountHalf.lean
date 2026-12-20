import Rule30.BobbinRelayRailCountStockShift

/-!
Moving only fourteen rays over the periodic tail preserves the
repeated pulses but destroys the delimiter. The output agrees
with no count, even when its unknown continuation is chosen freely.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Counter.Force
open RingScan Carry Shadow.Control
set_option Elab.async false
set_option maxHeartbeats 1200000

def half : Tape := (0xc3d : Nat).testBit
def Bad (s : Trace) := s=[cold,hot,warm,hot,warm] ∨ s=[cold,hot,warm,hot,hot]

theorem halfTable : walk pulse half 14=pulse ∧
    ∀i : Fin 14,fillTrace pulse half i.val=half i.val := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem stopTable : ∀ a b c d : Fin 3,
    Bad (walk [hot,trit a,trit b,trit c,trit d] half 14) := by
  unfold Bad;decide +kernel

variable {x y : Tape} {a w l k i j : Nat}

theorem damaged (h : state x a=hot) (r : Window x a 14 half) : Bad (trace x (a+14) 5) := by
  have t (q : Carry) : ∃ i,trit i=q := by
    cases q
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  obtain ⟨p,b⟩ := t (state (passes x 1) a)
  obtain ⟨q,c⟩ := t (state (passes x 2) a)
  obtain ⟨v,d⟩ := t (state (passes x 3) a)
  obtain ⟨u,e⟩ := t (state (passes x 4) a)
  have f : trace x a 5=[hot,trit p,trit q,trit v,trit u] := by rw [b,c,d,e,←h];rfl
  rw [r.sweep f]
  exact stopTable _ _ _ _

theorem track (r : Window x a 14 half) (h : Holds x a i) :
    Band x (a+14) 0 (7*(i+1)) ∧ Bad (trace (passes x (7*(i+1))) (a+14) 5) := by
  induction i generalizing x with
  | zero =>
    have t := (hasPulse h).1
    have b := r.cycle t halfTable.2
    refine ⟨fun k u => ?_,damaged (hasPulse h).2 b⟩
    rw [Nat.zero_add]
    exact digitAt ((r.sweep t).trans halfTable.1) k u
  | succ i ih =>
    rw [Holds,more,show length (i+1)=7+length i by unfold length;omega,join] at h
    obtain ⟨f,g⟩ := List.append_inj h (size _ _ 7)
    obtain ⟨b,t⟩ := ih (r.cycle f halfTable.2) g
    rw [←passes_add,show 7+7*(i+1)=7*(i+1+1) by omega] at t
    refine ⟨fun k u => ?_,t⟩
    rw [Nat.zero_add]
    by_cases p : k<7
    · exact digitAt ((r.sweep f).trans halfTable.1) k p
    have q := b (k-7) (by omega)
    rwa [←passes_add,show 7+(k-7)=k by omega,cycle (0+(k-7)) k (by omega)] at q

theorem impossible (r : Window x a 14 half) (h : Holds x a i) (g : Holds x (a+14) j) :
    False := by
  obtain ⟨b,t⟩ := track r h
  by_cases p : j<i
  · have y := b (7*(j+1)) (by omega)
    rw [(hasPulse g).2,cycle (0+7*(j+1)) 0 (by omega)] at y
    contradiction
  have c : state (passes x (7*(i+1))) (a+14)=cold ∧
      state (passes (passes x (7*(i+1))) 4) (a+14)≠cold := by
    unfold Bad at t
    simp only [trace,List.cons.injEq] at t
    rcases t with t|t <;> exact ⟨t.1,fun e => by have := t.2.2.2.2.1.symm.trans e;contradiction⟩
  by_cases d : i=j
  · subst j;rw [(hasPulse g).2] at c;have := c.1;contradiction
  have z := band g (Nat.le_refl _) (7*(i+1)+4) (by omega)
  rw [cycle (0+(7*(i+1)+4)) 4 (by omega),passes_add] at z
  exact c.2 z

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Counter.Force
