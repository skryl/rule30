import Rule30.QueueVetoRewriteClock

/-! No arming delay. Before the selected approach, even a
twelve-cell piece of the stamp is incompatible with the reference
wall. A downstream event excludes the last 47 candidate times. -/
namespace Rule30.QueueVeto.Rewrite
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)
open Generated (Match detector tested captured stamp)

theorem wall (t : Nat) : Lower (run anchor t) (-3) (9+t) := by
  induction t with
  | zero => exact lower _ _ _
  | succ t ih =>
    rw [run,Nat.add_succ]
    apply ih.next
    simpa using calm 0 t

private theorem differs : ∀ s : Fin 2, ∀ p : Fin 13, ¬∀ i : Fin 12,
    ground p.val i.val=ground 11 (3+s.val+i.val) := by decide +kernel

variable (n : Nat) (b : Bool)

theorem waiting (u : Nat) (l : u+47<date n) : ¬Match (run (start n b) u) := by
  intro m
  by_cases j : u≤entry n
  · have h := (Edge.restored (stopped n b) (date n)).2 u
      (by have := sum n;omega) 1 (by have := sum n;omega)
    exact Bool.false_ne_true (h.symm.trans m.now.2)
  have z (i : Int) (a : -15≤i) :
      run (start n b) u i=run anchor (u-entry n+parity n) (i+↑(parity n)) := by
    have p : u=entry n+(u-entry n) := by omega
    conv => lhs;rw [p,run_add]
    have v : run (run (start n b) (entry n)) (u-entry n) i=
        run (guide n) (u-entry n) i :=
      light_cone (fun k t _ => atEntry n b k (by rw [position,ray];omega))
    rw [v,guide,ahead,frame,←run_add]
  have h : parity n<2 := by unfold parity;omega
  let p := (9+(u-entry n+parity n))%13
  apply differs ⟨parity n,h⟩ ⟨p,by unfold p;omega⟩
  intro a
  change ground p a.val=ground 11 (3+parity n+a.val)
  have c : Lower (run anchor (u-entry n+parity n)) (-3) p :=
    (wall _).phase (by unfold p;omega)
  have d : Lower stamp 0 11 := lower _ _ _
  rw [←c,←d,←m _ (by omega) (by omega),z _ (by omega)]
  congr 1
  omega

theorem downstream (u : Nat) (l : u<201) : ¬hit (run (start n b) (date n+u)) (-41) := by
  rw [run_add,restored]
  cases b with
  | false => exact ((panel n false).send (polarity n false) 1).1.2 u l
  | true => exact ((panel n true).block (polarity n true)).1 1 u

theorem before (t : Nat) (l : t≤date n) : ¬Match (run (start n b) t) := by
  intro m
  by_cases a : t+47<date n
  · exact waiting n b t a m
  have s := m.later
  rw [←run_add,show t+129=date n+(t+129-date n) by omega] at s
  exact downstream n b _ (by omega) s

end Rule30.QueueVeto.Rewrite
