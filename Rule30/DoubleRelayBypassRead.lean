import Rule30.DoubleRelayBypassView

/-!
The two current rails determine whether the previous division was
exact. The live selector chooses between the ordinary arithmetic
and the single-unit Y loop. No last instruction or clock is supplied.
-/
namespace Rule30.Two.RelayBypass
open RelayBits (Stage up gap span slots phase pointer past closed)
open RelayRuler (Ready mask bias cancel last extent padding install launch encoding)
open Choice (board center distance)
open Choice.Index (tag)
open Ferry (Valid readJob)
open RelayTrack (Matches)

def find (t : Nat) : ListStep → Option (Config PC)
  | [] => none
  | (s,q)::xs => if t=s then some q else find t xs

def checkpoint (d : Nat) (a : Stage) (g : Bool) (t : Nat) :=
  let m := mode d a.magnitude
  if t=0 then some (source a m g) else find t (trace a m g)

def difference : Ferry.Job → Nat
  | .pair x y => gap x y/3
  | .send h p => (h+p)/3

def launchPC (j : Ferry.Job) (g : Bool) (t : Nat) :=
  let a := Stage.decode j
  checkpoint (difference j) a (g ^^ bias a) t

def inspect (z : Row) (c : Int) (s k t : Nat) : Option (Config PC) :=
  if t=0 then launchPC (readJob z c t s k) (z (c+74)) 0
  else if t=4 then launchPC (readJob (run z 1) c 5 s k) (z (c+74)) 4
  else if t=5 then launchPC (readJob z c 5 s k) (!z (c+73)) 5
  else if t<6 then none
  else if t≤8 ∧ closed (run z (8-t)) c then
    if t=8 then some (finish (z (c+76))) else none
  else
    let y := run z (1040-t)
    let j := readJob y (c-480) 0 s (k+1)
    let p := past j (y (c-406) ^^ bias (Stage.decode j))
    checkpoint (difference j) p.1 p.2 t

def current (z : Row) (b : Nat) :=
  let (m,t) := Choice.Index.read z b
  inspect z (6*m-480*((t/1040:Nat):Int)) (Ferry.total m) (t/1040) (t%1040)

variable {r z : Row} {n d pad k s b x y : Nat} {a : Stage} {g : Bool}

theorem original (p : Stage.Legal d a) : difference (a.raw d)=d := by
  by_cases h : ∃ i j, a=.pair i j
  · obtain ⟨i,j,rfl⟩ := h
    change gap i j=d at p
    rw [Stage.raw,difference]
    unfold gap up at *
    omega
  have q : Stage.Later a := fun i j t => h ⟨i,j,t⟩
  have l := Stage.short p q
  rw [q.raw,difference]
  unfold span at *
  omega

theorem previous (p : Stage.Legal d a) (h : 0<a.left) (g : Bool) (t : Nat) (l : 6≤t) :
    let q := past (a.raw d).next (a.pick g)
    checkpoint d q.1 q.2 t=checkpoint d a g t := by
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
        cases g <;> simp [checkpoint,trace,labels,times,Stage.times,Stage.pick,Stage.payment,
          Choice.select,find,a0,a5,source,Two.step,program,dec]
    | succ i =>
      cases j with
      | zero =>
        rw [Stage.raw,l,f]
        simp only [Ferry.Job.next,past,show (3*i+2+1-1+1)/3=i+1 by omega]
        cases g <;> simp [checkpoint,trace,labels,times,Stage.times,Stage.pick,Stage.payment,
          Choice.select,find,a0,a5,source,Two.step,program,dec]
      | succ j =>
        rw [Stage.raw,z,z,Ferry.Job.next]
        simp [past,checkpoint,trace,labels,times,Stage.times,find,a0,a5]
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

private theorem early (d : Nat) (a : Stage) (g : Bool) (t : Nat) (l : 0<t) (h : t<4) :
    checkpoint d a g t=none := by
  unfold checkpoint
  generalize mode d a.magnitude=m
  cases a
  case' pair x y => cases x <;> cases y
  case' second r u => cases r <;> cases u
  all_goals
    cases g <;> cases m <;> simp [checkpoint,trace,labels,times,Stage.times,Stage.head,Stage.payment,Stage.more,
      Stage.initial,Stage.credit,Choice.select,find,show t≠0 by omega,show t≠4 by omega,
      show t≠5 by omega,show t≠6 by omega,show t≠7 by omega,show t≠8 by omega,
      show t≠9 by omega,show t≠10 by omega,show t≠524 by omega,show t≠525 by omega,
      show t≠526 by omega,show t≠527 by omega]

private theorem late (d : Nat) (a : Stage) (g : Bool) (t : Nat) (l : 6≤t) (e : a.left=0) :
    checkpoint d a g t=(if t=8 then some (finish g) else none) := by
  rcases a.active.mp e with rfl|rfl <;> cases g <;>
    simp [checkpoint,trace,labels,times,Stage.times,find,show t≠0 by omega,show t≠5 by omega] <;> rfl

theorem located (v : Ready r n d a g pad) (w : Valid s k (a.raw d))
    (t : Nat) (l : t≤1040*n+8) (m : t<1040) :
    inspect (run (board r n pad) t) (center n pad) s k t=checkpoint d a g t := by
  by_cases p0 : t=0
  · subst t
    have p := (Choice.positioned r n pad 0 74).trans v.tape.launch.2.2.1
    simp only [inspect,launchPC,if_true,p,v.tape.readJob w 0 (by decide),Stage.recover v.valid,original v.valid,cancel]
  by_cases p4 : t=4
  · subst t
    simp [inspect,launchPC,← run_add,v.tape.readJob w 5 (by decide),v.tape.at4.1,cancel,Stage.recover v.valid,original v.valid]
  by_cases p5 : t=5
  · subst t
    have p := (Choice.positioned r n pad 5 73).trans v.tape.checks.2.2.1
    simp [inspect,launchPC,p,v.tape.readJob w 5 (by decide),Stage.recover v.valid,original v.valid]
  by_cases h : t<6
  · simp [inspect,p0,p4,p5,h,early d a g t (by omega) (by omega)]
  have e : (t≤8 ∧ closed (run (run (board r n pad) t) (8-t)) (center n pad)=true) ↔ n=0 := by
    by_cases i : t≤8
    · rw [← run_add,show t+(8-t)=8 by omega,v.endFlag,a.empty_iff,← v.size];simp [i]
    omega
  simp only [inspect,p0,p4,p5,h,e,if_false]
  cases n with
  | zero =>
    rw [if_pos rfl,late d a g t (by omega) v.size.symm]
    by_cases r0 : t=8
    · subst t
      have p := (Choice.positioned r 0 pad 8 76).trans v.tape.checks.2.2.2.2.2
      rw [p,last _ v.size.symm,Bool.xor_false]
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
      j,x.now,Stage.recover x.valid,cancel,original x.valid,← Stage.raw_next v.valid (by rw [← v.size];omega)]
    exact previous v.valid (by rw [← v.size];omega) g t (by omega)

theorem observed {t : Nat} (a : Matches mask (up x y) (up y x) g (1040*k+t) z)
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

theorem exact (x y : Nat) (g : Bool) {t b : Nat} (ht : t≤1040*slots x y+8)
    (hb : tag (extent x y)+t≤b) :
    current (run (encoding.row (Feedback.input x y g)) t) b=
      checkpoint (gap x y) (phase x y (t/1040)) (pointer x y g (t/1040)) (t%1040) := by
  let k := t/1040
  let u := t%1040
  have eq : t=1040*k+u := by unfold k u;omega
  have p : k≤slots x y := by unfold k;omega
  have l : u<1040 := by unfold u;omega
  obtain ⟨r,v,w,_,h⟩ := RelayRuler.atPass x y g k p
  have a : Matches mask (up x y) (up y x) g (1040*k+u) (run (install x y g) t) := by
    rw [← eq];exact fun _ _ => rfl
  rw [launch,observed a l (by omega) (by omega)]
  have e : run (install x y g) t=run (board r (slots x y-k) (padding x y)) u := by
    rw [eq,run_add,h]
  rw [e]
  exact located v w u (by omega) l

end Rule30.Two.RelayBypass
