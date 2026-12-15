import Rule30.CompassQueueFlareDockBoard
import Rule30.CompassQueueFlareAnswer

/-! A common terminal for arbitrary scheduled launches. Before
the launch the single clock executes all the raw instructions.
The phase and duration obligations remain separate. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Dock
open Fast (shape)
open Pulse (Word)
open CTS (next)
open Plan (Target)
open Focus.Path (seed state elapsed live)
open Couple (period)
open Prefix (alarm)

variable {p : Target} {w v : Word} {k n m : Nat}

theorem exchange (a : live p.prog w k) (e : elapsed p.prog w k=n)
    (b : live p.prog v k) (f : elapsed p.prog v k=m)
    (l : w.length=v.length) (z : (state p.prog w k).tape.head?≠some true)
    (y : (state p.prog v k).tape.head?=some true) :
    Copy.flip (run (board p w k n) (period p*n)) (pin p w.length k)=
      run (board p v k m) (period p*m) := by
  rw [arrival a e,arrival b f,flag,flag,decide_eq_false z,decide_eq_true y,l,pin,change]

theorem shared (a : live p.prog w k) (e : elapsed p.prog w k=n)
    (b : live p.prog v k) (f : elapsed p.prog v k=m)
    (l : w.length=v.length) :
    run (board p w k n) (period p*n)=run (board p v k m) (period p*m) ↔
      ((state p.prog w k).tape.head?=some true ↔ (state p.prog v k).tape.head?=some true) := by
  constructor
  · intro h
    rw [←signal a e,←signal b f,l,h]
  intro h
  rw [arrival a e,arrival b f,l,flag,flag]
  have r : decide ((state p.prog w k).tape.head?=some true)=
      decide ((state p.prog v k).tape.head?=some true) := by simp only [h]
  rw [r]

theorem prior (a : Couple.Path p w k) (e : elapsed p.prog w k=n) (i : Nat) (l : i<k) :
    let q := clock p w k n
    let u := elapsed p.prog w i
    let s := state p.prog w i
    let x := run q.x (period p*u)
    u<n ∧ ¬Key.event x ∧ ¬alarm.fires x ∧ ¬q.Mark p.prog.size p.mark.val (q.row u) ∧
    q.State s u ∧ q.parse (q.row u) (3*i) s.tape=true ∧
      ∃ t,0<t ∧ (∀ d,q.RawMove (shape p.prog) (q.row u) d ↔ d=t) ∧
        u+t=elapsed p.prog w (i+1) ∧ q.State (next s) (u+t) := by
  let q := clock p w k n
  have u := Focus.Path.earlier (raw p w k n) (initial p w k n) a.live l
  rw [e] at u
  have h : 0<period p := q.positive
  have z := Nat.mul_lt_mul_of_pos_left u h
  have r := Focus.Path.move (raw p w k n) (initial p w k n)
    (i:=i) (fun j d => a.live j (by omega))
  exact ⟨u,fun g => Nat.ne_of_lt z ((event (p:=p) e _).mp g),
    guarded (p:=p) e _ (Nat.le_of_lt z),fun g => (a i l).2 ((q.mark (p:=p) r.1).mpr g),r⟩

theorem read (a : live p.prog w k) (e : elapsed p.prog w k=n)
    (h : Queue.phase p.prog (3*k)=p.mark) :
    let q := clock p w k n
    let s := state p.prog w k
    q.State s n ∧ q.parse (q.row n) (3*k) s.tape=true ∧
      (q.Mark p.prog.size p.mark.val (q.row n) ↔ p.marked s) ∧
      (alarm.eventually q.x ↔ p.marked s) := by
  let q := clock p w k n
  obtain ⟨d,r⟩ := Focus.Path.reaches a
  rw [e] at r
  have g : q.E+n=launch (3*k) (state p.prog w k).tape := r
  have j : q.State (state p.prog w k) n := ⟨_,d,g⟩
  refine ⟨j,(q.parsed g ..).mpr ⟨rfl,rfl⟩,(q.mark (p:=p) j).symm,?_⟩
  dsimp only
  rw [installed,hears a e,Plan.Target.marked,d,h]
  simp

def answer (a : live p.prog w k) (e : elapsed p.prog w k=n)
    (h : Queue.phase p.prog (3*k)=p.mark)
    (r : Halts next p.marked (CTS.initial p.prog w) → p.marked (state p.prog w k)) :
    Couple.Answer p where
  w := w
  clock := clock p w k n
  loaded := raw ..
  launched := initial ..
  sound g := ⟨k,((clock p w k n).rawMarkedStep (p:=p) (raw ..)
    ((clock p w k n).start (initial ..)) k).mp ((read a e h).2.2.2.mp g)⟩
  answer g := by
    let q := clock p w k n
    have f := r ((q.rawObserver (p:=p) (raw ..) (initial ..)).mpr g)
    refine ⟨k,period p*n+flight p w.length k,
      (q.rawMarkedStep (p:=p) (raw ..) (q.start (initial ..)) k).mp f,?_,sent a e f.2⟩
    rw [rate,e,flight]
    omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Dock
