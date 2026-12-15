import Rule30.DoubleRelayRateView

/-!
The observer recovers the phase from the triangular number below
the remaining height. No list of instructions, original input, phase or
iteration count is supplied. The orientation comes from the packet.
-/
namespace Rule30.Two.RelayRate
open Recurrent Packet
open Choice (board center distance)
open Ferry (Valid payRow readJob receiver)
open RelayTrack (Matches)

def present (z : Row) (c : Int) (s k t : Nat) :=
  Stage.decode (readJob z c t s k)

def closed (z : Row) (c : Int) := !(z (c-8) || z (c-1))

def coming (z : Row) (c : Int) (s k t : Nat) :=
  let y := run z (1040-t)
  (present y (c-480) s (k+1) 0,y (c-406))

def inspect (z : Row) (c : Int) (s k t : Nat) : Option (Config PC) :=
  let q := coming z c s k t
  if t=0 then some ((present z c s k 0).source (z (c+74)))
  else if t=4 then (present (run z 1) c s k 5).at4 (z (c+74))
  else if t=5 then (present z c s k 5).at5 (!z (c+73))
  else if t=6 then (if closed (run z 2) c then none else q.1.at6 q.2)
  else if t=7 then (if closed (run z 1) c then none else q.1.at7 q.2)
  else if t=8 then (if closed z c then some (finish (z (c+76))) else none)
  else if t=524 then q.1.pay (receiver z c)
  else if t=525 then q.1.pay2 q.2
  else if t=526 then q.1.pay3 q.2
  else none

def current (z : Row) (b : Nat) :=
  let (m,t) := Choice.Index.read z b
  inspect z (6*m-480*((t/1040:Nat):Int)) (Ferry.total m) (t/1040) (t%1040)

variable {r z : Row} {n d pad k s b x y : Nat} {a : Stage} {g : Bool}

theorem Ready.here (v : Ready r n d a g pad) (w : Valid s k (a.raw d))
    (t : Nat) (l : t=0 ∨ t=5) :
    present (run (board r n pad) t) (center n pad) s k t=a := by
  rw [present,v.tape.readJob w t l,Stage.recover v.valid]

theorem Ready.now (v : Ready r n d a g pad) :
    board r n pad (center n pad+74)=g :=
  (Choice.positioned r n pad 0 74).trans v.tape.launch.2.2.1

theorem Ready.incoming (v : Ready r (n+1) d a g pad) (w : Valid s k (a.raw d)) (f : Bool)
    (z : Row) (t : Nat) (l : run z (1040-t)=board (Choice.returned r false f) n pad) :
    coming z (center (n+1) pad) s k t=(a.next,a.pick g ^^ f) := by
  have h : 0<a.left := by rw [← v.size];omega
  have p := v.feedback false f
  rw [Bool.xor_false] at p
  have t := w.step (by rw [Stage.raw_size];omega)
  rw [Stage.raw_next v.valid h] at t
  have u := p.here t 0 (by decide)
  rw [run] at u
  simp only [coming,l,show center (n+1) pad-480=center n pad by unfold center distance;omega,
    show center (n+1) pad-406=center n pad+74 by unfold center distance;omega,p.now,u]

theorem Ready.payRead (v : Ready r (n+1) d a g pad) (w : Valid s k (a.raw d)) (f : Bool) :
    let z := payRow r n pad f
    let c := center (n+1) pad
    inspect z c s k 524=a.next.pay (a.pick g ^^ f) ∧
    inspect (run z 1) c s k 525=a.next.pay2 (a.pick g ^^ f) ∧
    inspect (run z 2) c s k 526=a.next.pay3 (a.pick g ^^ f) := by
  have b := (v.tape.chosen f).2.2
  rw [Stage.picked v.valid] at b
  let z := payRow r n pad f
  have i := v.incoming w f z 524 (Ferry.resume _ _ _ _)
  have j := v.incoming w f (run z 1) 525 (by rw [← run_add];exact Ferry.resume _ _ _ _)
  have k0 := v.incoming w f (run z 2) 526 (by rw [← run_add];exact Ferry.resume _ _ _ _)
  unfold z at i j k0
  simp [inspect,i,j,k0,b]

theorem Ready.endFlag (v : Ready r n d a g pad) :
    closed (run (board r n pad) 8) (center n pad)=a.done := by
  obtain ⟨_,_,_,u,w,_⟩ := v.tape.checks
  rw [closed,show center n pad-8=center n pad+(-8) by omega,
    show center n pad-1=center n pad+(-1) by omega,Choice.positioned,Choice.positioned,u,w]
  apply Bool.eq_iff_iff.mpr
  rw [a.done_iff,← Stage.raw_size d a]
  generalize a.raw d=j
  cases j with
  | pair x y => cases x <;> cases y <;> simp [Ferry.Job.left,Ferry.Job.a,Choice.code]
  | send l q => cases l <;> simp [Ferry.Job.left,Ferry.Job.a,Choice.code]

theorem Ready.located (v : Ready r n d a g pad) (w : Valid s k (a.raw d))
    (t : Nat) (l : t≤1040*n+8) :
    inspect (run (board r n pad) t) (center n pad) s k t=a.checkpoint g t := by
  by_cases u : t=0
  · subst t
    have p := (Choice.positioned r n pad 0 74).trans v.tape.launch.2.2.1
    simp only [inspect,Stage.checkpoint,if_true,p,v.here w 0 (by decide)]
  by_cases m : t=4
  · subst t
    simp [inspect,Stage.checkpoint,← run_add,v.here w 5 (by decide),v.tape.at4.1]
  by_cases m0 : t=5
  · subst t
    have p := (Choice.positioned r n pad 5 73).trans v.tape.checks.2.2.1
    simp [inspect,Stage.checkpoint,p,v.here w 5 (by decide)]
  by_cases p : t=8
  · subst t
    have i := (Choice.positioned r n pad 8 76).trans v.tape.checks.2.2.2.2.2
    simp [inspect,Stage.checkpoint,v.endFlag,i]
  by_cases e : t=524 ∨ t=525 ∨ t=526
  · cases n with
    | zero => omega
    | succ n =>
      have h : a.done≠true := by rw [ne_eq,a.done_iff,← v.size];omega
      obtain ⟨p1,p2,p3⟩ := v.payRead w false
      simp only [payRow,if_neg (by decide : ¬false=true),Bool.xor_false,← run_add] at p1 p2 p3
      rcases e with eq|eq|eq <;> subst t
      · simpa [Stage.checkpoint,h] using p1
      · simpa [Stage.checkpoint,h] using p2
      simpa [Stage.checkpoint,h] using p3
  by_cases f : t=6 ∨ t=7
  · by_cases h : a.done=true
    · rcases f with eq|eq <;> subst t <;> simp [inspect,Stage.checkpoint,← run_add,v.endFlag,h]
    cases n with
    | zero => have := a.done_iff.mpr v.size.symm;contradiction
    | succ n =>
      have i := v.incoming w false (run (board r (n+1) pad) t) t (by
        rw [← run_add,show t+(1040-t)=1040 by omega,Choice.turn,Choice.returned_false])
      rcases f with eq|eq <;> subst t <;>
        simp [inspect,Stage.checkpoint,← run_add,v.endFlag,h,i]
  simp [inspect,Stage.checkpoint,u,m,m0,p,show t≠6 by omega,show t≠7 by omega,
    show t≠524 by omega,show t≠525 by omega,show t≠526 by omega]

theorem observed {t : Nat} (a : Matches Stage.mask (up x y) (up y x) g (1040*k+t) z)
    (l : t<1040) (ht : 1040*k+t≤1040*slots x y+8)
    (hb : Choice.Index.tag (extent x y)+↑(1040*k+t:Nat)≤b) :
    current z b=inspect z (center (slots x y-k) (padding x y)) (up x y+up y x) k t := by
  rw [current,a.recover ht hb]
  dsimp only
  rw [RelayTrack.total_eq,show (1040*k+t)/1040=k by omega,show (1040*k+t)%1040=t by omega]
  change inspect z (6*↑(extent x y)-480*↑k) _ _ _=_
  rw [show (6:Int)*↑(extent x y)-480*↑k=center (slots x y-k) (padding x y) by
      change (6:Int)*↑(distance (slots x y) (padding x y))-480*↑k=_
      unfold center distance;omega]

end Rule30.Two.RelayRate
