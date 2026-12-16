import Rule30.MovingReelRetryDetector

/-! The source result becomes a contact at site 13. Its consumer
forms the first sender at site 8. All further contacts originate
inside the same Rule 30 orbit. -/
namespace Rule30.MovingReel
namespace Retry
open CyclicScan hiding right
open ForwardLoom.Braid (view)
open Diagonal.Packets.Spatial (determines)
open Diagonal.Packets.Ground (right)

def seed (s : Register) (e : Row) :=
  assign (fun j => if j<21 then Mint.start.load (Retry.load feeder) (j-21) else e j)
    21 s.a s.b s.c

def Born (x : Row) (s : Register) := Producing (view x 21) (Retry.load feeder) .start s

theorem seed.starts (s : Register) (e : Row) : Born (seed s e) s := by
  constructor
  · intro j u
    rw [view,seed,assign,if_neg (by omega),if_neg (by omega),if_neg (by omega),
      if_pos (by omega),show 21+j-21=j by omega]
  · have a := rawHolds (view (seed s e) 21)
    simp [view,seed,assign] at a
    exact a
  exact Or.inl rfl

theorem seed.fixed (s r : Register) (e : Row) (i : Int) (l : i<21 ∨ 23<i) :
    seed s e i=seed r e i := by
  simp only [seed,assign,if_neg (show i≠21 by omega),if_neg (show i≠21+1 by omega),
    if_neg (show i≠21+2 by omega)]

theorem seed.east (s : Register) (e : Row) (j : Int) (u : 23<j) : seed s e j=e j := by
  rw [seed,assign,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]

variable {x : Row} {s : Register}

theorem Born.contact (g : Born x s) : run x 14 13=s.answer := by
  have q := Producing.word g
  rw [show view x 21=Twin.after x 0 21 by rfl,Twin.combine] at q
  exact q.control

theorem Born.sender (g : Born x s) : Sender (run x 24) (initial s.answer) := by
  have a := Producing.take g
  rw [show view x 21=Twin.after x 0 21 by rfl,Twin.combine,(Mint.initial s).1] at a
  rw [Sender,Dispatch,first]
  exact a

theorem Born.operates (g : Born x s) : Operating x 41 (initial s.answer) := by
  have a := g.sender.consume
  rwa [←run_add] at a

def event (t : Nat) := ∃k,t=14511+26734*k

theorem accepted.initial (v : Bool) (t : Nat) :
    accepted 41 (Retry.initial v) t ↔ v=false ∧ event t := by
  constructor
  · rintro ⟨k,rfl,h⟩
    rw [phase.initial] at h
    cases v
    · refine ⟨rfl,k/2,?_⟩
      have a : k%2≠0 := by intro e;simp [e] at h
      unfold moment speed
      omega
    simp at h
  rintro ⟨rfl,k,rfl⟩
  refine ⟨2*k+1,by unfold moment speed;omega,?_⟩
  rw [phase.initial]
  simp [show (2*k+1)%2=1 by omega]

theorem Born.signal (g : Born x s) (t : Nat) :
    (lamp.fires (run x t) ↔ run x 14 13=false ∧ event t) ∧
    (watch x t ↔ run x 14 13=false ∧ event t) := by
  rw [g.contact,(g.operates.detect (by decide) t).1,(g.operates.detect (by decide) t).2,
    accepted.initial]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem seed.west :
    ∃u d : Nat,0<d ∧ ∀s e,∀ j≤(-1:Int)-u,seed s e (j-d)=seed s e j := by
  let x := seed (save true) (fun _ => false)
  have g : Born x (save true) := seed.starts _ _
  have m : Receiving (run x 41) (initial (save true).answer) := g.operates
  have a := determines (r:=x) (a:=(-1:Int)-↑(41+speed:Nat))
    (d:=speed) (by decide) (s:=41) (t:=41+speed) (by decide) (by
      intro i l
      rw [right,right,run_add,m.trip.returns.1 _ (by omega),
        m.1 _ (by unfold speed at *;omega)]
      congr 1;omega)
  obtain ⟨u,d,h,_,w⟩ := a.repeats
  refine ⟨41+speed+u,d,h,?_⟩
  intro s e i j
  have eq := (Producing.west (seed.starts s e)).trans (Producing.west g).symm
  have b (z : Int) (l : z<21) : seed s e z=x z := by
    have r := eq (z-21) (by omega)
    rwa [view,view,show 21+(z-21)=z by omega] at r
  exact (b _ (by omega)).trans ((w i (by omega)).trans (b i (by omega)).symm)

end Retry
end Rule30.MovingReel
