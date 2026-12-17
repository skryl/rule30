import Rule30.PentaTollEastStrikeGridFifoCadenceDecode

/-! A causal one-cell path. Each new relative ray is visited for a
whole moving period, so one physical sample gives any requested
cell on that ray. The bound is independent of the western data. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader.Glide
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 1400

def depth (t : Nat) := t.log2-1
def site (t : Nat) : Int := (t:Int)-depth t
def trace (x : Row) (t : Nat) := run x t (site t)
def date (d t : Nat) := 2^(d+1)+t%2^(d+1)

theorem speed (t : Nat) : site t≤site (t+1) ∧ site (t+1)≤site t+1 := by
  have r := Needle.near (t+1)
  rw [Nat.add_sub_cancel] at r
  unfold site depth
  rcases r with e|⟨i,_,e,f⟩ <;> omega

theorem appointment (d t : Nat) : depth (date d t)=d := by
  rw [depth,date,logarithm (Nat.mod_lt _ (Nat.two_pow_pos _)),Nat.add_sub_cancel]

theorem periodic (x : Row) (blank : ∀i : Int,0<i → x i=false) (d t : Nat) :
    Cascade.frame x 0 (t%2^(d+1)) d=Cascade.frame x 0 t d := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases l : t<2^(d+1)
    · rw [Nat.mod_eq_of_lt l]
    rw [Nat.mod_eq_sub_mod (by omega),ih _ (by have := Nat.two_pow_pos (d+1);omega)]
    exact (Cascade.prefix_period x 0 blank (d+1) (t-2^(d+1)) d (by omega)).symm.trans
      (by rw [Nat.sub_add_cancel (by omega)])

theorem physical (x : Row) (blank : ∀i : Int,0<i → x i=false) (d t : Nat) :
    trace x (date d t)=run x t ((t:Int)-d) := by
  rw [trace,site,appointment]
  have a := Cascade.prefix_period x 0 blank (d+1) (t%2^(d+1)) d (by omega)
  rw [Nat.add_comm] at a
  simpa only [date,Cascade.frame,Int.zero_add] using a.trans (periodic x blank d t)

/-- A late listener can still read every cell a sufficient distance
behind the eastern ray. The distance grows only logarithmically in cut. -/
theorem late (x : Row) (blank : ∀i : Int,0<i → x i=false) (cut : Nat)
    (t : Nat) (i : Int) (h : i+↑cut.log2≤t) :
    let q := date ((t:Int)-i).toNat t
    cut<q ∧ trace x q=run x t i := by
  have g : cut<2^(((t:Int)-i).toNat+1) := Nat.lt_of_lt_of_le Nat.lt_log2_self
    (Nat.pow_le_pow_right (by decide) (by omega))
  exact ⟨by dsimp only [date];omega,
    by rw [physical x blank,show (t:Int)-↑((t:Int)-i).toNat=i by omega]⟩

/-- Global translation leaves the rule and every orbit unchanged in
the new coordinates. It can be made in Encoding.start alone. -/
def translated (x : Row) (h : Nat) : Row := fun i => x (i+h)
def shift (e : Encoding) (h : Word → Nat) : Encoding :=
  {e with start := fun w => e.start w-h w}

theorem shifted (e : Encoding) (h : Word → Nat) (w : Word) :
    (shift e h).row w=translated (e.row w) (h w) := by
  funext i
  dsimp only [shift,Encoding.row,translated]
  rw [show e.start w-↑(h w)-i-1=e.start w-(i+↑(h w))-1 by omega,
    show i-(e.start w-↑(h w))=i+↑(h w)-e.start w by omega]
  by_cases l : i<e.start w-↑(h w)
  · rw [if_pos l,if_pos (by omega)]
  rw [if_neg l,if_neg (by omega)]

theorem moved (x : Row) (h t : Nat) (i : Int) :
    run (translated x h) t i=run x t (i+h) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [run,run,Rule30.step,Rule30.step,ih,ih,ih,show i-1+↑h=i+↑h-1 by omega,
      show i+1+↑h=i+↑h+1 by omega]

/-- The integer shift can also respect the global western phase. -/
theorem phase (e : Encoding) (w v : Word) (h : Nat)
    (m : e.left.bits.length ∣ h) (s : e.start w=e.start v)
    (i : Int) (l : i+↑h<e.start w) :
    translated (e.row w) h i=e.row v i := by
  rw [translated,Encoding.row,Encoding.row,←s,if_pos l,if_pos (by omega)]
  have a : (e.start w-i-1).toNat=(e.start w-(i+↑h)-1).toNat+h := by omega
  rw [a]
  obtain ⟨k,rfl⟩ := m
  simp only [Period.read,Nat.add_mul_mod_self_left]

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader.Glide
