import Rule30.TrackGraftWrites

/-! An interruption in the last surviving low lane persists.
After one more generation the damaged 70-cell prefix falls onto
a two-cycle, regardless of the generation where it was cut. -/
namespace Rule30.TrackGraft
open TrackBrake (digit view Holds clock)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

def notch (j : Nat) := pattern true j ^^^ 8
def brokenA := 0x3364d317614cad3a13
def brokenB := 0x2b5202cec8ecad3a13
def Broken (u : Nat) := (∃j : Fin 4,u=notch j.val) ∨ u=brokenA ∨ u=brokenB
def collision (u : Nat) := (u <<< 16) ||| 1

variable {u : Nat}

theorem failed (j : Nat) : Broken (notch j) := by
  obtain ⟨i,_,_,_,h⟩ := representative j
  exact Or.inl ⟨i,by rw [notch,notch,(h true).1]⟩

theorem Broken.next (h : Broken u) : Broken (TrackBrake.iterate u 84 % 2^70) := by
  rcases h with ⟨i,rfl⟩|rfl|rfl
  · right;left;decide +revert +kernel
  · right;right;decide +kernel
  right;left;decide +kernel

theorem Broken.effects (h : Broken u) :
    u.testBit 3=false ∧ (TrackBrake.iterate (collision u) 84 % 2^86).testBit 85=false := by
  rcases h with ⟨i,rfl⟩|rfl|rfl
  · decide +revert +kernel
  · decide +kernel
  decide +kernel

theorem Broken.after (h : Broken u) (m : Nat) :
    ∃v : Nat,Broken v ∧ Holds (view (digit u) (84*m)) 70 v := by
  induction m with
  | zero => exact ⟨u,h,fun _ _ => by rw [Nat.mul_zero,TrackBrake.start]⟩
  | succ m ih =>
    obtain ⟨v,a,b⟩ := ih
    rw [Nat.mul_succ,TrackBrake.again]
    exact ⟨_,a.next,b.after 84⟩

variable {x : Row} {d j : Nat}

def pin (d j : Nat) : Int := ↑(endTime d)+3-↑(clock j)
def interrupt (x : Row) (d j : Nat) := flip (run x (clock j)) (pin d j)

theorem Portal.live (h : Portal x d true) (_l : clock j≤leadTime d) (i : Int)
    (a : -2*↑(leadTime d)+2*↑(clock j)≤i) (g : i≤69) :
    run x (clock j) (↑(endTime d)+i-↑(clock j))=digit (pattern true j) i := by
  rw [h.transfer _ _ g,←runs true j i (by omega)]
  have q := TrackBrake.cone (a:=0) (j:=i) (t:=clock j)
    (x:=frontRow (leadTime d) true) (y:=digit true.toNat)
    (by intro n r _;rw [Int.zero_add,front_east _ _ _ (by omega)])
  rwa [Int.zero_add] at q

theorem Portal.high (h : Portal x d true) (l : clock j≤leadTime d) :
    run x (clock j) (pin d j)=true := by
  obtain ⟨i,_,_,_,e⟩ := representative j
  rw [pin,h.live l _ (by omega) (by decide),(e true).1]
  exact (show ∀n : Fin 4,digit (pattern true n.val) 3=true by decide +kernel) i

theorem Portal.damage (h : Portal x d true) (l : clock j≤leadTime d) (i : Int)
    (a : -2*↑(leadTime d)+2*↑(clock j)≤i) (g : i≤69) :
    interrupt x d j (↑(endTime d)-↑(clock j)+i)=digit (notch j) i := by
  rw [interrupt,flip,pin,show ↑(endTime d)-↑(clock j)+i=↑(endTime d)+i-↑(clock j) by omega,
    h.live l i a g,notch,show (8:Nat)=2^3 by decide,digit,digit,Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases b : 0≤i
  · simp only [if_pos b,show 3=i.toNat ↔ ↑(endTime d)+i-↑(clock j)=↑(endTime d)+3-↑(clock j)
        by omega]
    split <;> simp_all
  rw [if_neg b,if_neg b,if_neg (by omega)]

end Rule30.TrackGraft
