import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLogicLatchArchive

/-!
The cylinder equalities give real gates together. At one and the same
time there are any prescribed number of disjoint runs. Each includes
the physical input transfer, gate, and wiring to the next register.
The windows get longer as the level grows. Their data are endogenous
and may be correlated.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic.Trio.Latch.Archive
set_option Elab.async false
set_option maxHeartbeats 1100000

def Gate (x : Row) (t : Nat) (p : Int) :=
    Rule30.run x (t+48) (p-9)=Rule30.run x t p ∧
    Rule30.run x (t+64) (p-6)=
      (!Rule30.run x t p && (Rule30.run x (t+48) (p-1) || Rule30.run x (t+48) (p+2))) ∧
    Rule30.run x (t+128) (p-16)=Rule30.run x (t+64) (p-6)

def Window (x : Row) (t : Nat) (p : Int) (d : Nat) :=
  ∀q<d, Gate x (t+128*q) (p-16*↑q)

def date (n h j r : Nat) := level n h j+r*gap n h (level n h j)

variable {n h w m k j i : Nat}

theorem ongoing (a : armed w) (m d : Nat) :
    Window (row w) (128*m) (3-16*↑m) d := by
  intro q _
  rw [show 128*m+128*q=128*(m+q) by omega,
    show (3:Int)-16*↑m-16*↑q=3-16*↑(m+q:Nat) by omega]
  exact direct a _

theorem offset (w k m q u : Nat) (v : Int) :
    Rule30.run (row w) (128*m+128*q+u) (pos m k-16*↑q+v)=
    view w m k (128*q+u) (-16*↑q+v) := by
  unfold view
  congr 1 <;> omega

theorem replay (a : armed w) (s : Saved w h m k) :
    Window (row w) (128*m) (pos m k) (span h k) := by
  intro q l
  have g := ongoing a k (span h k) q l
  rw [show (3:Int)-16*↑k=pos k k by unfold pos;omega] at g
  have b (u : Nat) (v : Int) (u' : u≤128) (v' : -16≤v) :
      Rule30.run (row w) (128*m+128*q+u) (pos m k-16*↑q+v)=
        Rule30.run (row w) (128*k+128*q+u) (pos k k-16*↑q+v) := by
    rw [offset,offset]
    exact s _ _ (by omega)
  have c : Rule30.run (row w) (128*m+128*q) (pos m k-16*↑q)=
      Rule30.run (row w) (128*k+128*q) (pos k k-16*↑q) := by
    simpa only [Nat.add_zero,Int.add_zero] using b 0 0 (by decide) (by decide)
  unfold Gate at *
  simp only [Int.sub_eq_add_neg] at b c g ⊢
  rw [b 48 (-9) (by decide) (by decide),c,b 64 (-6) (by decide) (by decide),
    b 48 (-1) (by decide) (by decide),b 48 2 (by decide) (by decide),
    b 128 (-16) (by decide) (by decide)]
  exact g

/-- Simultaneous gate trains together with the original running head.
The final window starts at the original head when r=0. -/
theorem parallel (a : armed w) (hw : w<2^n) (h j r : Nat) :
    let m := date n h j r
    (∀d, Window (row w) (128*m) (3-16*↑m) d) ∧
    (∀i≤j, Window (row w) (128*m) (pos m (level n h i)) (span h (level n h i))) ∧
    (∀i l : Nat, i<l → l≤j →
      pos m (level n h l)+128*↑(span h (level n h l))+2 <
      pos m (level n h i)-144*↑(span h (level n h i))) := by
  exact ⟨ongoing a _,fun _ l => replay a (returnAt hw l r),
    fun _ _ e _ => separate _ _ _ e⟩

/-- Every generated result is physically used at the following gate. -/
theorem following {x : Row} {t : Nat} {p : Int} (a : Window x t p 2) :
    let y := Rule30.run x (t+64) (p-6)
    Rule30.run x (t+176) (p-25)=y ∧
    Rule30.run x (t+192) (p-22)=
      (!y && (Rule30.run x (t+176) (p-17) || Rule30.run x (t+176) (p-14))) := by
  have g := a 0 (by decide)
  have b := a 1 (by decide)
  rw [show p-16*↑(0:Nat)=p by omega] at g
  rw [show p-16*↑(1:Nat)=p-16 by omega] at b
  unfold Gate at b g
  rw [show p-16-9=p-25 by omega,show p-16-6=p-22 by omega,
      show p-16-1=p-17 by omega,show p-16+2=p-14 by omega] at b
  exact ⟨b.1.trans g.2.2,b.2.1.trans (by rw [g.2.2])⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic.Trio.Latch.Archive
