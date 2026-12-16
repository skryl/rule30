import Rule30.DoubleRelayBobbinTrackPostGlintMeetPin

/-! The static western preparation uses only a reference 01
calculation. Replacing both inputs does not disturb the west at
any earlier tick or at the instant of first NOR generation. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Glint.Meet.Match
open Rotor.Front.Pair.Compass.Queue.Flare
open Center.Reverse (word short)
open ForwardLoom.Echo (interrupted restart)
set_option Elab.async false

structure Ready (T p : Nat) : Prop where
  long : 4≤T
  even : T%2=0
  fit : Pin.Fits T p

variable {T p t : Nat}

theorem Ready.pos (h : Ready T p) : 1≤p := by have := h.fit.1;omega

theorem reference (T p : Nat) :
    install T p false true=Pin.install (operand T p false true) T p := by
  funext j
  rw [install]
  split
  · rfl
  rw [Pin.install,if_neg (by omega)]

private theorem sharedAt (h : Ready T p) (a b : Bool) (e : t<T) :
    let x := run (install T p a b) t
    let i : Int := ↑p-↑T+↑t
    x i=decide (t%2=1) ∧ (x i || x (i+1))=true := by
  have f := shared a b h.long h.even e
  dsimp only at f
  rw [←ray _ _ h.long h.pos,←ray _ _ h.long h.pos,Int.natCast_zero,Int.add_zero] at f
  exact f

theorem common (h : Ready T p) (a b : Bool) (g : t≤T) (j : Int) (l : j<↑p-↑T+↑t) :
    run (install T p a b) t j=run (install T p false true) t j := by
  induction t generalizing j with
  | zero => rw [run,run,install,install,if_pos (by omega),if_pos (by omega)]
  | succ t ih =>
    let i : Int := ↑p-↑T+↑t
    have u := sharedAt h a b (show t<T by omega)
    have v := sharedAt h false true (show t<T by omega)
    have now : run (install T p a b) t i=run (install T p false true) t i :=
      u.1.trans v.1.symm
    have both (k : Int) (bnd : k≤i) :
        run (install T p a b) t k=run (install T p false true) t k := by
      by_cases q : k=i
      · rw [q,now]
      exact ih (by omega) _ (by unfold i at *;omega)
    rw [run,run,Rule30.step,Rule30.step,ih (by omega) (j-1) (by omega)]
    by_cases r : j=i
    · rw [r,localRule,localRule,u.2,v.2]
    rw [both j (by unfold i;omega),both (j+1) (by unfold i at *;omega)]

theorem port (h : Ready T p) (a b : Bool) : Pin.Port (run (install T p a b) T) p := by
  have w := Pin.holds (operand T p false true) T p
  rw [←reference] at w
  constructor
  · intro i l
    rw [common h a b (Nat.le_refl T) _ (by omega)]
    exact w.1 i l
  rw [←w.2]
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases s : j<9
  · rw [Center.word_bit _ _ s,Center.word_bit _ _ s,common h a b (Nat.le_refl T) _ (by omega)]
  have n : 2^9≤2^j := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) n),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) n)]

theorem meeting (h : Ready T p) (a b : Bool) :
    run (install T p a b) T p= !(a || b) :=
  (mid a b h.long h.even h.pos).2.2

theorem detector (h : Ready T p) (a b : Bool) :
    Column.detects (install T p a b) ↔ a=false ∧ b=false := by
  rw [Pin.alarm h.fit (port h a b),meeting h]
  cases a <;> cases b <;> decide

theorem gate (h : Ready T p) (a b : Bool) (s : Nat) :
    interrupted (install T p a b) 1 s ↔ a=false ∧ b=false := by
  have u := h.fit.ready (port h a b)
  rw [ForwardLoom.Echo.restart u (by decide : (1:Int)+1<site 0),←Column.equivalence u,detector h]

theorem heartbeat (h : Ready T p) (a b : Bool) :
    Column.Heartbeat.intact (install T p a b) ↔ (a || b)=true := by
  have u := h.fit.ready (port h a b)
  rw [Column.Heartbeat.exact_clock u,←Column.equivalence u,detector h]
  cases a <;> cases b <;> decide

theorem verdict (h : Ready T p) (a b : Bool) :
    Pin.Passage.Verdict (fun u => run (install T p a b) u 2) (!(a || b)) (T+2*p-3) := by
  simpa only [meeting h,show (p:Int).toNat=p from rfl] using Pin.Passage.record (port h a b) h.fit

theorem reversed (h : Ready T p) (a b : Bool) :
    Pin.Passage.Verdict (Pin.Passage.movie (install T p a b) T p) (a || b) (T+2*p-3) := by
  have f : Pin.Passage.Open (install T p a b) T p 0 := by intro i g;omega
  have z := Pin.Passage.toggle (t:=T) (a:=p) (d:=0) (by simpa using port h a b)
    (by simpa using h.fit) f
  simpa only [Nat.add_zero,Int.natCast_zero,Int.sub_zero,show (p:Int).toNat=p from rfl,meeting h,Bool.not_not] using z

end Rule30.DoubleRelay.Bobbin.Track.Post.Glint.Meet.Match
