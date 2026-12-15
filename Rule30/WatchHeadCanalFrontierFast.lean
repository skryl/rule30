import Rule30.WatchHeadCanalFrontierWindow

/-! One short eastern patch per phase attains the lower bound for
all stations simultaneously. No spacer or schedule is supplied. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Frontier

def packed (j : Fin 13) := block j.val+2^41*seed j.val
def source (b : Int) (j : Fin 13) := lay (b-41) (j.val+2) (packed j)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem dispatched : ∀ j : Fin 13,
    inspect sends (139-j.val) (j.val+2) (packed j)=true := by decide +kernel

theorem layout : ∀ j : Fin 13, packed j % 2^41=block j.val ∧
    packed j >>> 41=seed j.val ∧ seed j.val<64 := by decide +kernel

theorem east (b : Int) (j : Fin 13) (i : Nat) :
    source b j (b+1+↑i)=(seed j.val).testBit i := by
  rw [source,show b+1+↑i=b-41+1+↑(41+i:Nat) by omega,upper,
    ←(layout j).2.1,Nat.testBit_shiftRight]

theorem west (b : Int) (j : Fin 13) : Lower (source b j) b (j.val+1) := by
  intro i
  by_cases l : i<41
  · have r : 40-i<41 := by omega
    have e : (packed j).testBit (40-i)=(block j.val).testBit (40-i) := by
      rw [←(layout j).1,Nat.testBit_mod_two_pow,decide_eq_true r,Bool.true_and]
    rw [source,show b-↑i=b-41+1+↑(40-i:Nat) by omega,upper,e,bits j ⟨40-i,r⟩]
    simp only [show 40-(40-i)=i by omega]
  rw [source,show b-↑i=b-41-↑(i-41:Nat) by omega,lower]
  have a := skew (j.val+1) (i-41)
  rw [show i-41+41=i by omega] at a
  exact congrArg Prod.fst a.symm

theorem attained (b : Int) (j : Fin 13) (n : Nat) :
    First (source b j) (b-41*↑(n+1:Nat)) (interval j n) := by
  obtain ⟨a,h⟩ := signal (dispatched j) (b-41)
  rw [show b-41*↑(n+1:Nat)=b-41-41*↑n by omega]
  exact (deliver a h n).1

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Frontier
