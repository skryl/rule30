import Rule30.ForwardLoomBraidPulse110Causal

/-! Truncating the western half-line after n commands still gives
the exact alarm equivalence for every start before tick 18n.
This includes windows ending after the final command. -/
namespace Rule30.ForwardLoom.Braid.Pulse110
open Packet (Has)
open Routing.Op (readied)

theorem Plan.finiteTurn (p : Plan) {k n : Nat} (h : k<n) (r : Fin 18) :
    alarm (p.finite Phase.high.data n) (18*k+r.val) ↔ r.val=0 ∧ trigger p k := by
  let x := p.finite Phase.high.data n
  have g : Holds (atTurn x k) (p.phase k).data := by
    rw [←p.orbit]
    exact p.finiteRun _ (by omega)
  obtain ⟨a,_⟩ := p.ready (fun _ => false) k
  have q : Has (atTurn (p.board (fun _ => false)) k) (-27) 27 (bits (p.arm k)) :=
    (readied (safe _) a).1
  have cmd : Has (atTurn x k) (-27) 27 (bits (p.arm k)) := by
    intro i l
    rw [q i l]
    apply light_cone
    intro j v _
    unfold site at v
    rw [show x=p.finite Phase.high.data n by rfl,Plan.finite,if_neg (by omega)]
    rfl
  rw [←show marker (atTurn x k) r.val (-↑(r.val/2)) ↔
    r.val=0 ∧ trigger p k from localIff (u:=p.arm k) cmd g r]
  unfold alarm marker
  apply forall_congr'
  intro i
  rw [atTurn,view_run,view,←run_add,site,←Nat.add_assoc]
  rw [show (-9:Int)*↑k+ -↑(r.val/2)= -↑((18*k+r.val)/2) by omega]

theorem Plan.finiteAlarm (p : Plan) {t n : Nat} (h : t<18*n) :
    alarm (p.finite Phase.high.data n) t ↔ ∃k,t=18*k ∧ trigger p k := by
  constructor
  · intro a
    have z := p.finiteTurn (k:=t/18) (n:=n) (by omega) ⟨t%18,by omega⟩
    dsimp only at z
    rw [show 18*(t/18)+t%18=t by omega] at z
    obtain ⟨w,b⟩ := z.mp a
    exact ⟨t/18,by omega,b⟩
  rintro ⟨k,rfl,b⟩
  exact (p.finiteTurn (k:=k) (n:=n) (by omega) ⟨0,by decide⟩).mpr ⟨rfl,b⟩

end Rule30.ForwardLoom.Braid.Pulse110
