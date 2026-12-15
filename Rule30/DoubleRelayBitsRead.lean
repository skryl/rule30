import Rule30.DoubleRelayBitsPhase

/-!
Sample one launch by its two rails and the packet. The small
within-pass table supplies at most ten more instruction labels.
After tick five the next launch determines the preceding job.
Only the first comparison direction may be lost by then, when both
possibilities already have the same post-comparison amounts and PC.
-/
namespace Rule30.Two.RelayBits
open Recurrent Packet
open Choice (board center distance)
open Ferry (Valid readJob)
open RelayTrack (Matches)

def find (t : Nat) : ListStep → Option (Config PC)
  | [] => none
  | (s,q)::xs => if t=s then some q else find t xs

def checkpoint (a : Stage) (g : Bool) (t : Nat) :=
  if t=0 then some (a.source g) else find t (trace a g)

def present (z : Row) (c : Int) (s k t : Nat) :=
  Stage.decode (readJob z c t s k)

def closed (z : Row) (c : Int) := !(z (c-8) || z (c-1))

def past (j : Ferry.Job) (v : Bool) : Stage × Bool :=
  match j with
  | .pair _ _ => (.pair 1 1,false)
  | .send h 1 =>
    let w := (h+1)/3
    if v then (.pair w 0,false) else (.pair 0 w,false)
  | .send h p =>
    let a := Stage.decode (.send (h+1) (p-1))
    (a,v ^^ a.turn)

def inspect (z : Row) (c : Int) (s k t : Nat) : Option (Config PC) :=
  if t=0 then some ((present z c s k 0).source (z (c+74)))
  else if t=4 then checkpoint (present (run z 1) c s k 5) (z (c+74)) 4
  else if t=5 then checkpoint (present z c s k 5) (!z (c+73)) 5
  else if t<6 then none
  else if t≤8 ∧ closed (run z (8-t)) c then
    if t=8 then some (finish (z (c+76))) else none
  else
    let y := run z (1040-t)
    let p := past (readJob y (c-480) 0 s (k+1)) (y (c-406))
    checkpoint p.1 p.2 t

def current (z : Row) (b : Nat) :=
  let (m,t) := Choice.Index.read z b
  inspect z (6*m-480*((t/1040:Nat):Int)) (Ferry.total m) (t/1040) (t%1040)

variable {r z : Row} {n d pad k s b x y : Nat} {a : Stage} {g : Bool}

theorem previous (p : Stage.Legal d a) (h : 0<a.left) (g : Bool) (t : Nat) (l : 6≤t) :
    let q := past (a.raw d).next (a.pick g)
    checkpoint q.1 q.2 t=checkpoint a g t := by
  by_cases e : ∃ i j, a=.pair i j
  · obtain ⟨i,j,rfl⟩ := e
    have a0 : t≠0 := by omega
    have a5 : t≠5 := by omega
    have z (i j : Nat) : up (i+1) (j+1)=up i j+1 := by unfold up;omega
    have l (i : Nat) : up (i+1) 0=3*i+2+1 := by unfold up;omega
    have f (i : Nat) : up 0 i=0 := by unfold up;omega
    cases i with
    | zero =>
      cases j with
      | zero => contradiction
      | succ j =>
        rw [Stage.raw,l,f]
        simp only [Ferry.Job.next,past,show (3*j+2+1-1+1)/3=j+1 by omega]
        cases g <;> simp [checkpoint,trace,labels,Stage.times,Stage.pick,Stage.payment,
          Choice.select,find,a0,a5,Stage.source,Two.step,program,dec]
    | succ i =>
      cases j with
      | zero =>
        rw [Stage.raw,l,f]
        simp only [Ferry.Job.next,past,show (3*i+2+1-1+1)/3=i+1 by omega]
        cases g <;> simp [checkpoint,trace,labels,Stage.times,Stage.pick,Stage.payment,
          Choice.select,find,a0,a5,Stage.source,Two.step,program,dec]
      | succ j =>
        rw [Stage.raw,z,z,Ferry.Job.next]
        simp [past,checkpoint,trace,labels,Stage.times,find,a0,a5]
  have w : Stage.Later a := fun i j u => e ⟨i,j,u⟩
  have k := Stage.short p w
  have q : a.pick g=(g ^^ a.turn) := by
    cases a <;> first | rfl | exact False.elim (w _ _ rfl)
  rw [w.raw,Ferry.Job.next]
  have u := Stage.recover p
  rw [w.raw] at u
  generalize v : span d-a.left=i at u ⊢
  cases i with
  | zero => omega
  | succ i =>
    simp only [past,show a.left-1+1=a.left by omega,Nat.add_sub_cancel,u,q]
    cases a.turn <;> cases g <;> rfl

theorem Ready.here (v : Ready r n d a g pad) (w : Valid s k (a.raw d))
    (t : Nat) (l : t=0 ∨ t=5) :
    present (run (board r n pad) t) (center n pad) s k t=a := by
  rw [present,v.tape.readJob w t l,Stage.recover v.valid]

theorem Ready.now (v : Ready r n d a g pad) :
    board r n pad (center n pad+74)=g :=
  (Choice.positioned r n pad 0 74).trans v.tape.launch.2.2.1
theorem Ready.endFlag (v : Ready r n d a g pad) :
    closed (run (board r n pad) 8) (center n pad)=a.empty := by
  obtain ⟨_,_,_,u,w,_⟩ := v.tape.checks
  rw [closed,show center n pad-8=center n pad+(-8) by omega,
    show center n pad-1=center n pad+(-1) by omega,Choice.positioned,Choice.positioned,u,w]
  apply Bool.eq_iff_iff.mpr
  rw [a.empty_iff,← Stage.raw_size d a]
  generalize a.raw d=j
  cases j with
  | pair x y => cases x <;> cases y <;> simp [Ferry.Job.left,Ferry.Job.a,Choice.code]
  | send l q => cases l <;> simp [Ferry.Job.left,Ferry.Job.a,Choice.code]


private theorem early (a : Stage) (g : Bool) (t : Nat) (l : 0<t) (h : t<4) :
    checkpoint a g t=none := by
  cases a
  case' pair x y => cases x <;> cases y
  case' second r u => cases r <;> cases u
  all_goals
    cases g <;> simp [checkpoint,trace,labels,Stage.times,Stage.head,Stage.payment,Stage.more,
      Stage.initial,Stage.credit,Choice.select,find,show t≠0 by omega,show t≠4 by omega,
      show t≠5 by omega,show t≠6 by omega,show t≠7 by omega,show t≠8 by omega,
      show t≠9 by omega,show t≠10 by omega,show t≠524 by omega,show t≠525 by omega,
      show t≠526 by omega,show t≠527 by omega]

private theorem late (a : Stage) (g : Bool) (t : Nat) (l : 6≤t) (e : a.left=0) :
    checkpoint a g t=(if t=8 then some (finish g) else none) := by
  rcases a.active.mp e with rfl|rfl <;> cases g <;>
    simp [checkpoint,trace,labels,Stage.times,find,show t≠0 by omega,show t≠5 by omega] <;> rfl

theorem Ready.located (v : Ready r n d a g pad) (w : Valid s k (a.raw d))
    (t : Nat) (l : t≤1040*n+8) (m : t<1040) :
    inspect (run (board r n pad) t) (center n pad) s k t=checkpoint a g t := by
  by_cases p0 : t=0
  · subst t
    have p := (Choice.positioned r n pad 0 74).trans v.tape.launch.2.2.1
    simp only [inspect,checkpoint,if_true,p,v.here w 0 (by decide)]
  by_cases p4 : t=4
  · subst t
    simp [inspect,← run_add,v.here w 5 (by decide),v.tape.at4.1]
  by_cases p5 : t=5
  · subst t
    have p := (Choice.positioned r n pad 5 73).trans v.tape.checks.2.2.1
    simp [inspect,p,v.here w 5 (by decide)]
  by_cases h : t<6
  · simp [inspect,p0,p4,p5,h,early a g t (by omega) (by omega)]
  have e : (t≤8 ∧ closed (run (run (board r n pad) t) (8-t)) (center n pad)=true) ↔ n=0 := by
    by_cases i : t≤8
    · rw [← run_add,show t+(8-t)=8 by omega,v.endFlag,a.empty_iff,← v.size];simp [i]
    omega
  simp only [inspect,p0,p4,p5,h,e,if_false]
  cases n with
  | zero =>
    rw [if_pos rfl,late a g t (by omega) v.size.symm]
    by_cases r0 : t=8
    · subst t
      have p := (Choice.positioned r 0 pad 8 76).trans v.tape.checks.2.2.2.2.2
      rw [p]
    rw [if_neg r0,if_neg r0]
  | succ n =>
    have x := v.next
    have j := x.tape.readJob (s:=s) (k:=k+1) (by
      rw [← Stage.raw_next v.valid (by rw [← v.size];omega)]
      exact w.step (by rw [Stage.raw_size,← v.size];omega)) 0 (Or.inl rfl)
    rw [run] at j
    rw [if_neg (by omega),← run_add,show t+(1040-t)=1040 by omega,Choice.turn,
      show center (n+1) pad-480=center n pad by unfold center distance;omega,
      show center (n+1) pad-406=center n pad+74 by unfold center distance;omega,
      j,x.now,← Stage.raw_next v.valid (by rw [← v.size];omega)]
    exact previous v.valid (by rw [← v.size];omega) g t (by omega)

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

end Rule30.Two.RelayBits
