import Rule30.GridRevisitMajorityHigherTripleBranch

/-!
The unshifted 48-tick panel presents 10 followed by 00 instead of
11 followed by an active pair. One initial tick converts all gaps
of length at least two. The zero gap has a separate direct proof.
The excluded gap one is never a first changed pin of that clock.
-/
namespace Rule30.Grid.Revisit.Majority.Higher.Triple
set_option Elab.async false
set_option maxHeartbeats 1000000

structure Original (x : Row) (p : Int) (j : Nat) (h d e : Bool) : Prop where
  lead : x p=true
  idle : x (p+1)=false
  first : x (p+2)=false
  second : x (p+3)=false
  clear : ∀k<j,x (p-1-↑k)=false
  one : x (p-1-↑j)=h
  two : x (p-2-↑j)=d
  three : x (p-3-↑j)=e

def originalBit (j : Nat) (h : Bool) := if odd j then h else h ^^ odd (j/2)
def originalOp (j : Nat) (h d e : Bool) :=
  if j=0 then e else
  if odd (j/2) then (!e) ^^ (d && !h) else e ^^ h ^^ odd j
def site (p : Int) (j : Nat) := station (p-↑(j/2:Nat)) (odd j)

variable {x : Row} {p : Int} {j t : Nat} {h d e : Bool}

private theorem Original.initial (g : Original x p j h d e) :
    step x (p+1)=true ∧ step x (p+2)=false := by
  rw [step,step,show p+1-1=p by omega,show p+1+1=p+2 by omega,
    show p+2-1=p+1 by omega,show p+2+1=p+3 by omega,g.lead,g.idle,g.first,g.second]
  exact ⟨rfl,rfl⟩

theorem Original.reduce (g : Original x p (j+2) h d e) :
    Track (step x) (p-1) j true h (d ^^ h) (e ^^ (d || h)) := by
  let z := put x (p+1) true
  have eq (i : Int) (l : i≤p) : z i=x i := if_neg (by omega)
  have r : Track z p (j+2) false h d e := by
    refine ⟨(eq p (by omega)).trans g.lead,if_pos rfl,?_,?_,?_,?_,?_⟩
    · unfold z
      rw [put,put,if_neg (by omega),if_neg (by omega),g.first,g.second];rfl
    · intro k l
      rw [eq _ (by omega),g.clear k l]
    · rw [eq _ (by omega),g.one]
    · rw [eq _ (by omega),g.two]
    rw [eq _ (by omega),g.three]
  have a (i : Int) (l : i≤p) : step x i=step z i := by
    rw [step,step,eq _ (by omega),eq _ (by omega)]
    by_cases b : i=p
    · subst i;rw [g.lead];rfl
    rw [eq _ (by omega)]
  have s := r.reduce
  refine ⟨(a _ (by omega)).trans s.lead,(a _ (by omega)).trans s.side,?_,
    fun k l => (a _ (by omega)).trans (s.clear _ l),
    (a _ (by omega)).trans s.first,(a _ (by omega)).trans s.second,
    (a _ (by omega)).trans s.third⟩
  rw [show p-1+2=p+1 by omega,g.initial.1]
  rfl

private theorem Original.zero (g : Original x p 0 h d e) :
    let z := step (step x)
    z p=d ∧ z (p+1)=h ∧ z (p-1)=(!(e ^^ h ^^ d)) ∧ high z (p+1) := by
  have i := g.initial
  have s : step x p=(!h) ∧ step x (p-1)=(!d) ∧
      step x (p-2)=(e ^^ (d || h)) := by
    have a : x (p-1)=h := by simpa using g.one
    have b : x (p-2)=d := by simpa using g.two
    have c : x (p-3)=e := by simpa using g.three
    simp [step,show p-1-1=p-2 by omega,show p-2-1=p-3 by omega,
      show p-2+1=p-1 by omega,localRule,a,b,c,g.lead]
  have f (y : Row) (i : Int) : step y i=localRule (y (i-1)) (y i) (y (i+1)) := rfl
  dsimp only
  rw [high,show p+1+1=p+2 by omega,show p+1+2=p+3 by omega,
    f (step x) p,f (step x) (p+1),f (step x) (p-1),f (step x) (p+2),f (step x) (p+3),
    show p-1-1=p-2 by omega,show p-1+1=p by omega,show p+1-1=p by omega,
    show p+1+1=p+2 by omega,show p+2-1=p+1 by omega,show p+2+1=p+3 by omega,
    show p+3-1=p+2 by omega,i.1,i.2,s.1,s.2.1,s.2.2]
  generalize step x (p+3)=a
  generalize step x (p+3+1)=b
  clear i s g
  revert a b h d e
  decide +kernel

private theorem after (x : Row) (n : Nat) : run x (n+1)=run (step x) n := by
  rw [Nat.add_comm,run_add];rfl

private theorem later (x : Row) (p : Int) (t : Nat) :
    atPair x p (t+1) ↔ atPair (step x) (p-1) t := by
  rw [atPair,atPair,after x (t+1),show p-↑(t+1:Nat)+1=p-1-↑t+1 by omega]

theorem Original.interrupt (g : Original x p j true d e) (l : j≠1) :
    (∀t<j/2,¬atPair x p t) ∧ atPair x p (j/2) := by
  by_cases n : j=0
  · subst j
    refine ⟨fun t f => False.elim (by omega),?_⟩
    rw [show (0:Nat)/2=0 from rfl,atPair,run,run]
    rw [Int.natCast_zero,Int.sub_zero,failed,show p+1-1=p by omega,
      show p+1+1=p+2 by omega,g.initial.1,g.initial.2,g.zero.1,g.zero.2.1]
    simp
  obtain ⟨k,r⟩ := Nat.exists_eq_add_of_le (show 2≤j by omega)
  rw [Nat.add_comm] at r
  subst j
  ·
    have r := g.reduce.firstFailure
    rw [show (k+2)/2=k/2+1 by omega,later]
    refine ⟨?_,r.2⟩
    intro t ht
    cases t with
    | zero =>
      have u := g.reduce
      have d : step x p=true := by simpa using u.side
      have a (y : Row) (i : Int) (b : y (i-1)=true) (c : y i=true) :
          ¬failed y (i+1) := by
        rw [failed,show i+1-1=i by omega,step,step,show i+1-1=i by omega,b,c]
        simp [localRule]
      rw [atPair,Int.natCast_zero,Int.sub_zero]
      exact a _ _ u.lead d
    | succ t =>
      rw [later]
      exact r.1 t (by omega)

theorem Original.branch (g : Original x p j h d e) (l : j≠1) :
    let z := run x (j/2+2)
    let i := site p j
    z i=originalBit j h ∧ high z i ∧ run z 2 i=originalOp j h d e := by
  by_cases n : j=0
  · subst j
    obtain ⟨a,b,c,q⟩ := g.zero
    dsimp only
    rw [site,show (0:Nat)/2=0 from rfl,station,if_neg (by decide : ¬odd 0=true),
      originalBit,if_neg (by decide : ¬odd 0=true),originalOp,if_pos rfl,
      show odd (0/2)=false by rfl,Bool.xor_false,Int.natCast_zero,
      run,run,run,Int.sub_zero,parity q,show p+1-2=p-1 by omega,show p+1-1=p by omega,a,b,c]
    exact ⟨rfl,q,(by decide : ∀e h d : Bool,(!(e ^^ h ^^ d) ^^ d ^^ !h)=e) _ _ _⟩
  obtain ⟨k,r⟩ := Nat.exists_eq_add_of_le (show 2≤j by omega)
  rw [Nat.add_comm] at r
  subst j
  ·
    have r := g.reduce
    have u := r.highWith (fun _ => .inl (by rw [show p-1+3=p+2 by omega,g.initial.2]))
    have z := r.compute.arithmetic u
    have s : run (step x) (k/2+2) (site (p-1) k)=signal (odd k) (odd (k/2)) h := by
      have v := r.compute
      rw [site]
      cases a : odd k <;> rw [a] at v
      · exact v.2.2.2.1
      exact v.2.2.1
    have o : odd (k+2)=odd k := by unfold odd;rw [show (k+2)%2=k%2 by omega]
    have i : site p (k+2)=site (p-1) k := by
      rw [site,site,o,show p-↑((k+2)/2:Nat)=p-1-↑(k/2:Nat) by omega]
    have v : ∀a b h d e : Bool,
        signal a b h=(if a then h else h ^^ !b) ∧
        arithmetic a b h (d ^^ h) (e ^^ (d || h)) =
          (if !b then (!e) ^^ (d && !h) else e ^^ h ^^ a) := by decide
    dsimp only
    rw [i,show (k+2)/2+2=k/2+2+1 by omega,after,s,originalBit,originalOp,
      if_neg (by omega : k+2≠0),o,show (k+2)/2=k/2+1 by omega,toggle]
    exact ⟨(v _ _ _ d e).1,u,z.trans (v _ _ _ _ _).2⟩

theorem Original.restore (g : Original x p j true d e) (l : j≠1) :
    let z := run x (j/2+2)
    let i := site p j
    let normal := originalBit j false
    z i=(!normal) ∧ step (put z i normal) (i+1)=(!step z (i+1)) ∧
      run (put z i normal) 2 i=(!run z 2 i) := by
  dsimp only
  have b := g.branch l
  have a : originalBit j true=(!originalBit j false) := by
    unfold originalBit;cases odd j <;> cases odd (j/2) <;> rfl
  have u := use b.2.1 (originalBit j false)
  have f : ∀y i,high y i → step y (i+1)=(!y i) := by
    intro y i v
    rw [step,Int.add_sub_cancel,show i+1+1=i+2 by omega,localRule,show (_ || _)=true from v]
    simp
  rw [u.1,u.2,f _ _ b.2.1,b.1,a]
  exact (by decide : ∀s w : Bool,(!s)=(!s) ∧ (!s)=(!(!(!s))) ∧
    (w ^^ !s ^^ s)=(!w)) _ _

end Rule30.Grid.Revisit.Majority.Higher.Triple
