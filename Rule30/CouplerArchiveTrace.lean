import Rule30.CouplerArchiveResult

/-! A single stationary cell reads the growing record. The two
observations begin at the same offset from their respective cuts.
Neither trajectory receives a new command or an intervention. -/
namespace Rule30.Coupler.Archive
open Center.Reverse (word short)
open MovingReel.March
open ForwardLoom.Braid (view view_run)
set_option maxRecDepth 16000
set_option maxHeartbeats 600000
set_option Elab.async false

variable {x y : Row} {i j : Int} {m n k r s t u v w : Nat} {a b c d e f : Bool}

def TraceAt (x : Row) (r : Nat) (i : Int) (t : Nat) := run (frame x r) t i

def advanceBy (i : Int) (n : Nat) := (budget (2*n)+(-i).toNat+25)/26
def horizon (i : Int) (n : Nat) := 52*advanceBy i n

theorem retained (w : ∀j≤i,x j=y j)
    (e : ∀s≤t,run x s i=run y s i) : ∀j≤i,run x t j=run y t j := by
  induction t with
  | zero => simpa [run] using w
  | succ t ih =>
    have q := ih (fun s l=>e s (by omega))
    intro j l
    by_cases d : j=i
    · rw [d];exact e _ (by omega)
    rw [run,run,step,step,q _ (by omega),q _ (by omega),q _ (by omega)]

theorem shifted (x : Row) (r k : Nat) (i : Int) :
    frame x (r+k) i=TraceAt x r (-26*↑k+i) (52*k) := by
  have q : frame x (r+k)=station (frame x r) (2*k) := by
    rw [frame,frame,Echo.compose,show 5+2*(r+k)=5+2*r+2*k by omega]
  rw [q,station,view,TraceAt,show 26*(2*k)=52*k by omega,
    show position (2*k)= -26*↑k by unfold position;omega]

theorem covered (l : Ready x a b c) (p : Ready y d e f) (g : i<0)
    (h : ∀t≤horizon i n,TraceAt x r i t=TraceAt y s i t) :
    word (frame x (r+advanceBy i n)) 0 (budget (2*n))=
    word (frame y (s+advanceBy i n)) 0 (budget (2*n)) := by
  have w (j : Int) (m : j≤i) : frame x r j=frame y s j := by
    rw [(alive l r).1 j (by omega),(alive p s).1 j (by omega)]
  apply Center.words_equal
  intro j u
  rw [shifted,shifted]
  exact retained w h _ (by unfold advanceBy;omega)

theorem recoverTrace (l : Ready x a b c) (g : i<0)
    (a₁ : k≤r) (a₂ : r≤k+n) (b₁ : k≤s) (b₂ : s≤k+n)
    (h : ∀t≤horizon i n,TraceAt x r i t=TraceAt x s i t) : r=s := by
  have f := covered l l g h
  have q := recover (k:=k+advanceBy i n) l (by omega) (by omega) (by omega) (by omega) f
  omega

theorem jointTrace (g : i<0) (a₁ : k≤r) (a₂ : r≤k+n) (b₁ : k≤s) (b₂ : s≤k+n) :
    (∀t≤horizon i n,TraceAt (Triple.start a b c) r i t=TraceAt (Triple.start d e f) s i t)
      ↔ (a,b,c,r)=(d,e,f,s) := by
  constructor
  · intro h
    have f' := covered (literal a b c) (literal d e f) g h
    have z := (joint (k:=k+advanceBy i n) (n:=n) (r:=r+advanceBy i n) (s:=s+advanceBy i n)
      (by omega) (by omega) (by omega) (by omega)).mp f'
    simp only [Prod.mk.injEq,Nat.add_right_cancel_iff] at z ⊢
    exact z
  intro h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl,rfl,rfl,rfl⟩ := h
  exact fun _ _=>rfl

theorem responds (l : Ready x a b c) (g : i<0) (u : r<s) :
    ∃t≤horizon i (s-r),TraceAt x r i t≠TraceAt x s i t := by
  by_cases z : ∀t≤horizon i (s-r),TraceAt x r i t=TraceAt x s i t
  · have h := recoverTrace (k:=r) l g (by omega) (by omega) (by omega) (by omega) z
    omega
  apply Classical.byContradiction
  intro q
  exact z (fun t m=>Classical.byContradiction (fun h=>q ⟨t,m,h⟩))

theorem delayed (l : Ready x a b c) (g : i<0) (k w : Nat) :
    ∃r s,k≤r ∧ r<s ∧ s≤k+2^w ∧
      (∀j<↑w,frame x r j=frame x s j) ∧
      (∀t : Nat, i+↑t<↑w → TraceAt x r i t=TraceAt x s i t) ∧
      ∃t≤horizon i (s-r),TraceAt x r i t≠TraceAt x s i t := by
  obtain ⟨r,s,o,u,v,h,_⟩ := deeper l k w
  have p (j : Int) (d : j<↑w) : frame x r j=frame x s j := by
    by_cases z : j<0
    · rw [(alive l r).1 j z,(alive l s).1 j z]
    simpa using inside (i:=j) h (by omega) d
  refine ⟨r,s,o,u,v,p,?_,responds l g u⟩
  intro t d
  exact light_cone (fun j _ f=>p j (by omega))

end Rule30.Coupler.Archive
