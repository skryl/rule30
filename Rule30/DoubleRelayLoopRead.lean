import Rule30.DoubleRelayLoopView

/-!
The observer recovers the phase by integer square root of the
remaining height. No list of instructions, original input, phase or
iteration count is supplied. The orientation comes from the packet.
-/
namespace Rule30.Two.Loop
open Recurrent Packet
open Choice (board center distance)
open Ferry (Matches Valid payRow readJob receiver)

def present (z : Row) (c : Int) (s k t : Nat) :=
  Stage.decode (readJob z c t s k)

def coming (z : Row) (c : Int) (s k t : Nat) :=
  present (run z (1040-t)) (c-480) s (k+1) 0

def inspect (z : Row) (c : Int) (s k t : Nat) : Option (Config PC) :=
  if t=0 then some ((present z c s k 0).source (z (c+74)))
  else if t=4 then (present (run z 1) c s k 5).at4 (z (c+74))
  else if t=5 then (present z c s k 5).at5 (!z (c+73))
  else if t=8 then if z (c-8) || z (c-1) then none else some (finish (z (c+76)))
  else if t=524 then (coming z c s k 524).pay (receiver z c)
  else if t=525 then (coming z c s k 525).extra (run z 515 (c-406))
  else none

def current (z : Row) (b : Nat) :=
  let (m,t) := Choice.Index.read z b
  inspect z (6*m-480*((t/1040:Nat):Int)) (Ferry.total m) (t/1040) (t%1040)

variable {r z : Row} {n d pad k s b x y : Nat} {a : Stage} {g : Bool}

theorem Ready.here (v : Ready r n d a g pad) (w : Valid s k (a.raw d))
    (t : Nat) (l : t=0 ∨ t=5) :
    present (run (board r n pad) t) (center n pad) s k t=a := by
  rw [present,v.tape.readJob w t l,Stage.recover v.valid]

private theorem wire (u w g : Bool) :
    (evolve (Choice.checkWord u w g) 4).testBit 89=g := by decide +revert +kernel

theorem Ready.at4 (v : Ready r n d a g pad) :
    run (board r n pad) 4 (center n pad+74)=g ∧
    run (board r n pad) 4 (center n pad+72)=g := by
  have h := (v.tape.command.append v.tape.legal.data).after (m:=100) 4 (by decide)
  rw [Choice.positioned,Choice.positioned]
  exact ⟨(h 89 (by decide)).symm.trans (wire _ _ g),v.tape.launch.2.2.2⟩

theorem Ready.now (v : Ready r n d a g pad) :
    board r n pad (center n pad+74)=g :=
  (Choice.positioned r n pad 0 74).trans v.tape.launch.2.2.1

theorem Ready.payRead (v : Ready r (n+1) d a g pad) (w : Valid s k (a.raw d)) (f : Bool) :
    let z := payRow r n pad f
    let c := center (n+1) pad
    inspect z c s k 524=a.next.pay (a.pick g ^^ f) ∧
    inspect (run z 1) c s k 525=a.next.extra (a.pick g ^^ f) := by
  have h : 0<a.left := by rw [← v.size];omega
  have p := v.feedback false f
  rw [Bool.xor_false] at p
  have t := w.step (by rw [Stage.raw_size];omega)
  rw [Stage.raw_next v.valid h] at t
  have u := p.here t 0 (by decide)
  rw [run] at u
  have e := p.now
  have b := (v.tape.chosen f).2.2
  rw [Stage.picked] at b
  dsimp only
  simp only [inspect,show (524:Nat)≠0 by decide,show (524:Nat)≠4 by decide,
    show (524:Nat)≠5 by decide,show (524:Nat)≠8 by decide,
    show (525:Nat)≠0 by decide,show (525:Nat)≠4 by decide,
    show (525:Nat)≠5 by decide,show (525:Nat)≠8 by decide,
    show (525:Nat)≠524 by decide,false_and,if_false,if_true,coming]
  rw [show 1040-524=516 by decide,show 1040-525=515 by decide,← run_add,
    show 1+515=516 by decide,Ferry.resume,b,
    show center (n+1) pad-480=center n pad by unfold center distance;omega,
    show center (n+1) pad-406=center n pad+74 by unfold center distance;omega,e,u]
  exact ⟨rfl,rfl⟩

private theorem ended (v : Ready r n d a g pad) :
    inspect (run (board r n pad) 8) (center n pad) s k 8=a.checkpoint g 8 := by
  obtain ⟨_,_,_,u,w,p⟩ := v.tape.checks
  simp only [inspect,Stage.checkpoint,show (8:Nat)≠0 by decide,show (8:Nat)≠4 by decide,
    show (8:Nat)≠5 by decide,if_false,if_true]
  rw [show center n pad-8=center n pad+(-8) by omega,
    show center n pad-1=center n pad+(-1) by omega,Choice.positioned,Choice.positioned,
    Choice.positioned,u,w,p]
  simp only [a.done_iff,← Stage.raw_size d a]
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
    simp [inspect,Stage.checkpoint,← run_add,v.here w 5 (by decide),v.at4.1]
  by_cases m0 : t=5
  · subst t
    have p := (Choice.positioned r n pad 5 73).trans v.tape.checks.2.2.1
    simp [inspect,Stage.checkpoint,p,v.here w 5 (by decide)]
  by_cases p : t=8
  · subst t;exact ended v
  by_cases e : t=524 ∨ t=525
  · cases n with
    | zero => omega
    | succ n =>
      obtain ⟨p1,p2⟩ := v.payRead w false
      simp only [payRow,if_neg (by decide : ¬false=true),Bool.xor_false,← run_add] at p1 p2
      rcases e with eq|eq <;> subst t
      · exact p1
      exact p2
  simp [inspect,Stage.checkpoint,u,m,m0,p,show t≠524 by omega,show t≠525 by omega]

theorem observed {t : Nat} (a : Matches (up x y) (up y x) g (1040*k+t) z)
    (l : t<1040) (ht : 1040*k+t≤1040*slots x y+8)
    (hb : Choice.Index.tag (extent x y)+↑(1040*k+t:Nat)≤b) :
    current z b=inspect z (center (slots x y-k) (padding x y)) (up x y+up y x) k t := by
  rw [current,a.recover ht hb]
  dsimp only
  rw [Ferry.total_eq,show (1040*k+t)/1040=k by omega,show (1040*k+t)%1040=t by omega]
  change inspect z (6*↑(extent x y)-480*↑k) _ _ _=_
  rw [show (6:Int)*↑(extent x y)-480*↑k=center (slots x y-k) (padding x y) by
      change (6:Int)*↑(distance (slots x y) (padding x y))-480*↑k=_
      unfold center distance;omega]

end Rule30.Two.Loop
