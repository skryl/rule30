import Rule30.CompassBellApertureSevenReviseRun

/-!
In all four contexts, two complete periods are still undisturbed at
the common read after the single-site change. Each selector therefore
responds as it would to the pair (true,true).
-/
namespace Rule30.Watched.Control.Seven.Edge.Duet.Revise
open FeedRail
open PairGate (Gate eval)

def floor : Nat := 0x20b0c161

theorem blank : Prefix (wall 5) 30 floor := by
  have h : ∀ i : Fin 30,wall 5 (1+↑i.val)=floor.testBit i.val := by decide +kernel
  exact fun i l => h ⟨i,l⟩

variable {N : Nat} {a b : Bool}

theorem position (h : 14≤N) (a b : Bool) :
    Prefix (run (intervene N (flight N a b)) (time N-774)) 30 floor := by
  obtain ⟨_,u,v,_⟩ := bounds a b
  have l : time N-777<due (N-2) a b-777 := by unfold time due;omega
  have g := Loop.naturalLeft (stable (N:=N-2) (by omega) a b) (d:=time N-777)
    (fun i p => (postponed (N:=N-2) (a:=a) (b:=b) (by omega)).2 i (by omega))
  have q : reset N a b=shift (15*2) (reset (N-2) a b) := by
    rw [←push,Nat.sub_add_cancel (by omega)]
  intro i p
  rw [show time N-774=3+(time N-777) by unfold time;omega,run_add,
      ←reset,q,moved,shift,g _ (by omega),←blank i p,wall,wall,
      show (1+↑i-↑(15*2:Nat):Int)%15=(1+↑i)%15 by omega,
      show (time N-777)%7=5%7 by unfold time;omega]

set_option maxHeartbeats 40000000
set_option maxRecDepth 30000

theorem check (g : Gate) :
    Motion.check 1 1 (· == (eval g true true).toNat) (Motion.pulses 49 (program g))
      ⟨30,[floor]⟩=true := by decide +revert +kernel

theorem finalPair {s : Row} (u : Prefix s 30 floor) (g : Gate) :
    Result (paste (reader g) s) (eval g true true) 49 := by
  have a : capture s 64%2^30=floor := by
    have q : floor%2^30=floor := by decide
    rw [←q]
    apply Match.clip
    intro i l
    rw [captured _ _ _ (by omega),u i l]
  apply finishAt (by decide)
  obtain ⟨l,v⟩ := Motion.sound (x:=capture s 64) (p:=⟨30,[floor]⟩)
    (List.mem_singleton.mpr a) (check g)
  have t : (pulses g).map Motion.Op.pulse=Motion.pulses 49 (program g) := by
    simp [pulses,Motion.pulses,Function.comp_def]
  rw [←t] at l v
  have k := Match.same (n:=1) (beq_iff_eq.mp v) 0 (by decide)
  rw [show (eval g true true).toNat.testBit 0=eval g true true by
    cases eval g true true <;> rfl] at k
  have z := travelBits terminal l
  rw [show (pulses g).length=49 by simp [pulses]] at z
  exact ⟨_,k,z⟩

end Rule30.Watched.Control.Seven.Edge.Duet.Revise
