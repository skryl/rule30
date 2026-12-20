import Rule30.TrackSpoolSecondTable

/-! Place the table on the same physical orbit by viewing the row
24 ticks before a prefix return. No intervention accompanies a
read. The width parameter r counts twenty-site panels on each side
of the one hundred transient sites. -/
namespace Rule30.TrackSpool.Second
open HiddenTile.Ivy.Fifo (Word)
open Cross (cross border fill)
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000

def lane (r : Nat) (b : Bool) := fill stock r ++ (core b ++ fill stock r)
def span (r : Nat) := 20*(2*r+5)
def width (r : Nat) := 20*r
def ribbon (r : Nat) (bs : Word) := bs.flatMap (lane r)
def origin (z : Int) (r : Nat) := z-↑(width r)
def post (z : Int) (r : Nat) := origin z r-100
def lower (z : Int) (r : Nat) := z-↑(span r)
def time (e : Nat) := 30*2^e-24
def Fits (x : Row) (z : Int) (r : Nat) (bs : Word) :=
  Cross.view x 0 z (ribbon r bs).length=ribbon r bs
def Live (x : Row) (s : Nat) (z : Int) (u : Count) (r : Nat) (bs : Word) :=
  u.fits bs ∧ border x s z 24=entry u ∧ Cross.view x (s+24) z (ribbon r bs).length=ribbon r bs

variable {x : Row} {s e r : Nat} {z : Int} {u : Count} {b : Bool} {bs : Word}

theorem size (r : Nat) : (fill stock r).length=width r := Cross.size _ _
theorem display (u : Count) (r : Nat) : (fill (panel u) r).length=width r := by
  rw [Cross.size,small];rfl

theorem space (r : Nat) (b : Bool) : (lane r b).length=span r := by
  rw [lane,List.length_append,List.length_append,size,show (core b).length=100 from rfl]
  unfold span width;omega

theorem measure (r : Nat) (bs : Word) : (ribbon r bs).length=span r*bs.length := by
  induction bs with
  | nil => simp [ribbon]
  | cons b bs ih =>
    rw [ribbon,List.flatMap_cons,List.length_append,space,←ribbon,ih,
      List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem transfer (u : Count) (r : Nat) :
    cross (entry u) (fill stock r)=(entry u,fill (panel u) r) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [fill,Cross.join,(persistent u).1];dsimp only;rw [ih];rfl

theorem process (a : u.valid b) (r : Nat) :
    cross (entry u) (lane r b)=(entry (u.step b),
      fill (panel u) r ++ (burst u b ++ fill (panel (u.step b)) r)) := by
  rw [lane,Cross.join,transfer]
  dsimp only
  rw [Cross.join,(observe a).1,transfer]
  rfl

theorem future (e : Nat) : time e+24=30*2^e := by
  have := Nat.two_pow_pos e
  unfold time;omega

theorem lead (h : Front.East x z) (e : Nat) : border x (time e) z 24=entry .none := by
  have g (k : Nat) (i : Int) (v : 0<i) :
      Cross.raw x (time e+k) (z+i)=decide ((2*(1+↑k)-i)%5<3) := by
    rw [Cross.raw,Window.downstream h _ _ (by omega),Pulse.travel,Pulse.base]
    apply decide_eq_decide.mpr
    have l := future e
    omega
  simp (disch:=decide) only [border,g]
  decide +kernel

theorem live (h : Front.East x z) (f : Fits x z r bs)
    (k : Count.fits .none bs) (l : span r*bs.length≤e) : Live x (time e) z .none r bs := by
  refine ⟨k,lead h _,?_⟩
  rw [future,←Cross.later,Cross.recalled h (by rwa [measure])]
  exact f

theorem split (t : Nat) (a : Cross.view x t z (ribbon r (b::bs)).length=ribbon r (b::bs)) :
    Cross.view x t z (span r)=lane r b ∧
    Cross.view x t (lower z r) (ribbon r bs).length=ribbon r bs := by
  rw [ribbon,List.flatMap_cons,List.length_append,space,Cross.collect] at a
  exact List.append_inj a (by rw [Cross.length,space])

theorem pass (h : Live x s z u r (b::bs)) :
    Live x s (lower z r) (u.step b) r bs ∧
    Cross.view x s z (span r)=fill (panel u) r ++ (burst u b ++ fill (panel (u.step b)) r) := by
  have v := Count.parts h.1
  obtain ⟨a,t⟩ := split _ h.2.2
  have g := Cross.block x s z 24 (span r)
  rw [a,h.2.1,process v.1] at g
  exact ⟨⟨v.2,(congrArg Prod.fst g).symm,t⟩,(congrArg Prod.snd g).symm⟩

theorem parts (h : Live x s z u r (b::bs)) :
    Cross.view x s z (width r)=fill (panel u) r ∧
    Cross.view x s (origin z r) 100=burst u b ∧
    Cross.view x s (post z r) (width r)=fill (panel (u.step b)) r := by
  have g := (pass h).2
  rw [show span r=width r+(100+width r) by unfold span width;omega,Cross.collect] at g
  have t := List.append_inj g (by rw [Cross.length,display])
  have f := t.2
  rw [Cross.collect] at f
  exact ⟨t.1,List.append_inj f (by rw [Cross.length,bound])⟩

end Rule30.TrackSpool.Second
