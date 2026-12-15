import Rule30.DoubleRelayChoiceRead

/-!
Recover the complete current configuration from one row at an
instruction checkpoint. The two phase bits determine how far to
advance local cones to inspect the remaining unary tape. No previous
row, original counts, active height bound or instruction number is
supplied. The location c is still needed.
-/
namespace Rule30.Two.Choice
open Recurrent Recurrent.Line Packet Plan.Packed

def age (z : Row) (c : Int) : Nat :=
  if z (c+28) then (if z (c+27) then 7 else 6) else (if z (c+27) then 5 else 0)

/-- The two original unary flags are readable even after the first
debit. The label tells how to account for the increment and debits. -/
def now (z : Row) (c : Int) : Bool × Bool :=
  if z (c+28) then
    if z (c+27) then (!z (c-8),!z (c-2)) else (z (c-9),!z (c-5))
  else if z (c+27) then (z (c-9),!z (c-7)) else (z (c-13),!z (c-11))

def bead (z : Row) (c : Int) (k : Nat) : Bool × Bool :=
  if k=0 then now z c else
    let r := run z (1040*k-age z c)
    (r (c-480*k-13),!r (c-480*k-11))

def bound (c : Int) := c.toNat/480

def decode (z : Row) (c : Int) : Config PC :=
  let x := Feedback.count (fun k => (bead z c k).1) (bound c)
  let y := Feedback.count (fun k => (bead z c k).2) (bound c)
  match label z c with
  | .entry g => entry x y g
  | .test g => head x y g
  | .spare g _ => spare x y g
  | .other g _ => other x y g
  | p => ⟨p,0,0⟩

private theorem count_eq {f : Nat → Bool} {k : Nat} (n : Nat) (h : k≤n)
    (e : ∀ i≤k, f i=decide (i<k)) : Feedback.count f n=k := by
  induction n generalizing f k with
  | zero => rw [Feedback.count];omega
  | succ n ih =>
    rw [Feedback.count,e _ (by omega)]
    cases k with
    | zero => rfl
    | succ k =>
      rw [if_pos (decide_eq_true (by omega)),ih (k:=k) (by omega) (by
        intro i u;rw [e _ (by omega)];simp)]
      omega

private theorem paired {z w : Row} {c b : Int}
    (e : ∀ i : Int, -13≤i → i≤28 → z (c+i)=w (b+i)) :
    age z c=age w b ∧ now z c=now w b := by
  simp only [age,now,Int.sub_eq_add_neg,e 28 (by decide) (by decide),e 27 (by decide) (by decide),
    e (-2) (by decide) (by decide),e (-8) (by decide) (by decide),
    e (-5) (by decide) (by decide),e (-9) (by decide) (by decide),e (-7) (by decide) (by decide),
    e (-13) (by decide) (by decide),e (-11) (by decide) (by decide),and_self]

private theorem count_same {f g : Nat → Bool} (n : Nat) (h : ∀ i<n, f i=g i) :
    Feedback.count f n=Feedback.count g n := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [Feedback.count,Feedback.count,h _ (by omega),ih (g:=fun i => g (i+1)) (by
      intro i k;exact h _ (by omega))]

/-- The apparent forward probes in decode use just this finite piece
of the given row. -/
theorem local_decode {z w : Row} {c : Int}
    (h : ∀ j : Int, c-1520*↑(bound c)-13≤j → j≤c+560*↑(bound c)+75 → z j=w j) :
    decode z c=decode w c := by
  have p := paired (z:=z) (w:=w) (c:=c) (b:=c) (fun i l u => h _ (by omega) (by omega))
  have e (i : Nat) (hi : i<bound c) : bead z c i=bead w c i := by
    simp only [bead,p.1,p.2]
    split
    · rfl
    congr 1
    · apply light_cone;intro j l u;exact h _ (by omega) (by omega)
    congr 1
    apply light_cone;intro j l u;exact h _ (by omega) (by omega)
  have a := count_same (f:=fun k => (bead z c k).1) (g:=fun k => (bead w c k).1)
    (bound c) (fun i hi => congrArg Prod.fst (e i hi))
  have b := count_same (f:=fun k => (bead z c k).2) (g:=fun k => (bead w c k).2)
    (bound c) (fun i hi => congrArg Prod.snd (e i hi))
  rw [decode,decode,a,b,local_label (x:=z) (y:=w) (c:=c) (b:=c)
    (fun i l u => h _ (by omega) (by omega))]

variable {r : Row} {x y n d : Nat} {g : Bool}

private theorem clocks (a : Ready r n x y g d) :
    r 27=false ∧ r 28=false ∧ run r 5 27=true ∧ run r 5 28=false ∧
    run r 6 27=false ∧ run r 6 28=true ∧ run r 7 27=true ∧ run r 7 28=true := by
  have b := a.legal.data
  have u := b.after (m:=40) 5 (by decide)
  have v := b.after (m:=40) 6 (by decide)
  have w := b.after (m:=40) 7 (by decide)
  exact ⟨(b 27 (by decide)).symm.trans (by cases g <;> decide),
    (b 28 (by decide)).symm.trans (by cases g <;> decide),
    (u 22 (by decide)).symm.trans (by cases g <;> decide),
    (u 23 (by decide)).symm.trans (by cases g <;> decide),
    (v 21 (by decide)).symm.trans (by cases g <;> decide),
    (v 22 (by decide)).symm.trans (by cases g <;> decide),
    (w 20 (by decide)).symm.trans (by cases g <;> decide),
    (w 21 (by decide)).symm.trans (by cases g <;> decide)⟩

private theorem flags (a : Ready r n x y g d) (s : Nat) (hs : s=0 ∨ s=5 ∨ s=6 ∨ s=7) :
    let z := run (board r n d) s
    let c := center n d
    age z c=s ∧ now z c=(decide (x≠0),!decide (y=0)) := by
  have p := paired (z:=run (board r n d) s) (w:=run r s) (c:=center n d) (b:=0)
    (by intro i _ _;rw [positioned,Int.zero_add])
  dsimp only
  rw [p.1,p.2]
  obtain ⟨b,f,_⟩ := a.launch
  obtain ⟨j,k,_,l,m,_,u,v,_⟩ := a.taps
  obtain ⟨w0,q,i,h,o,w,t,w7⟩ := clocks a
  rcases hs with rfl|rfl|rfl|rfl <;>
    simp [age,now,w0,q,i,h,o,w,t,w7,b,f,j,k,l,m,u,v,show run r 0=r by rfl]

theorem Ready.beads (a : Ready r n x y g d) (s : Nat) (hs : s=0 ∨ s=5 ∨ s=6 ∨ s=7)
    (k : Nat) (hk : k≤n) :
    bead (run (board r n d) s) (center n d) k=(decide (k<x),decide (k<y)) := by
  obtain ⟨u,v⟩ := flags a s hs
  rw [bead,u]
  by_cases p : k=0
  · rw [if_pos p,v,p]
    simp [Nat.pos_iff_ne_zero]
  have h := a.read k hk
  dsimp only at h
  rw [if_neg p,← run_add,show s+(1040*k-s)=1040*k by omega,
    show center n d-480*k=center (n-k) d by unfold center distance;omega]
  dsimp only
  rw [h.1,h.2.1]
  simp;apply Bool.eq_iff_iff.mpr;simp

theorem Ready.recover (a : Ready r n x y g d) :
    let z := board r n d
    let c := center n d
    decode z c=entry x y g ∧ decode (run z 5) c=head x y g ∧
    decode (run z 6) c=spare x y g ∧ decode (run z 7) c=other x y g := by
  have h (s : Nat) (hs : s=0 ∨ s=5 ∨ s=6 ∨ s=7) :
      let z := run (board r n d) s
      let c := center n d
      Feedback.count (fun k => (bead z c k).1) (bound c)=x ∧
      Feedback.count (fun k => (bead z c k).2) (bound c)=y := by
    have u : n≤bound (center n d) := by unfold bound center distance;omega
    have := a.exactSize
    exact ⟨count_eq _ (by omega) (fun k l => congrArg Prod.fst (a.beads s hs k (by omega))),
      count_eq _ (by omega) (fun k l => congrArg Prod.snd (a.beads s hs k (by omega)))⟩
  obtain ⟨p,q,r,t⟩ := a.located
  obtain ⟨b,c⟩ := h 0 (by decide)
  obtain ⟨j,k⟩ := h 5 (by decide)
  obtain ⟨l,m⟩ := h 6 (by decide)
  obtain ⟨u,v⟩ := h 7 (by decide)
  rw [run] at b c
  dsimp only
  simp only [decode,p,q,r,t,b,c,j,k,l,m,u,v,entry,head,spare,other,and_self]

end Rule30.Two.Choice
