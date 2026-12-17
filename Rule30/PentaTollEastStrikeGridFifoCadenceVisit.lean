import Rule30.PentaTollEastStrikeGridFifoCadencePulses

/-! The same monotone path visits every desired relative ray at
every time residue, after any cutoff. This includes both the fixed
periodic test tails and the moving queue's dyadic periods. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader.Needle
open DoubleRelay.Bobbin
open Probe (fixedBoard)
open Entry (pitch reference)
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 1500

def slot (j : Int) (s p cut : Nat) := index j ((s+p).log2+cut.log2)
def visit (j : Int) (s p cut : Nat) := s+p*(2^slot j s p cut/p+1)

theorem arrives (j : Int) (s p cut : Nat) (h : 0<p) :
    cut<visit j s p cut ∧ move (visit j s p cut)=j := by
  let q := slot j s p cut
  let v := 2^q/p+1
  obtain ⟨b,a,_⟩ := reach j ((s+p).log2+cut.log2)
  have d : cut<2^q := Nat.lt_of_lt_of_le Nat.lt_log2_self
    (Nat.pow_le_pow_right (by decide) (by unfold q slot;omega))
  have u : s+p<2^q := Nat.lt_of_lt_of_le Nat.lt_log2_self
    (Nat.pow_le_pow_right (by decide) (by unfold q slot;omega))
  have k : 2^q<s+p*v ∧ s+p*v<2^q+2^q := by
    have := Nat.div_add_mod (2^q) p
    have := Nat.mod_lt (2^q) h
    unfold v
    rw [Nat.mul_succ]
    omega
  have l : (s+p*v).log2=q := by
    obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt k.1)
    rw [e];exact logarithm (by omega)
  have f : q%2=0 := by unfold q slot index;omega
  change cut<s+p*v ∧ move (s+p*v)=j
  exact ⟨by omega,by rw [move,l,bump,if_neg (by omega),Int.add_zero];exact a⟩

theorem distinct {x y : Row} {a q m : Nat} (h : Ring.spaced y a q) (g : Ring.varied y a)
    (p : q%3=1) (l : ∀i : Int, (m:Int)≤i → x i=false) (cut : Nat) :
    ∃t,cut<t ∧ (a:Int)≤move t ∧ trace y t=true ∧ trace x t=false := by
  obtain ⟨s,r,b,z⟩ := Ring.period h (by omega)
  obtain ⟨j,u,e,d⟩ := Ring.bright h p g s m
  let t := visit j s r cut
  obtain ⟨c,w⟩ : cut<t ∧ move t=j := arrives j s r cut b
  have k : Ring.row y t j=true :=
    (z s _ (Nat.le_refl _) j u).trans d
  refine ⟨t,c,by rw [w];omega,?_,?_⟩
  · rw [trace,sample,w]
    exact k
  rw [trace,sample,w,Ruler.frame,isolated _ _ _ (by intro i b _;exact l i (by omega))]
  exact l _ (by omega)

def guide (d t : Nat) :=
  decide ((↑(11+d+2*pitch:Nat):Int)≤move t) && trace (reference d) t
def horizon (t : Nat) := (site t).toNat+t

variable {n : Nat} (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

def recording := trace (fixedBoard p s).x

theorem diverge (d : Nat) (h : d=2 ∨ d=6) (cut : Nat) :
    ∃t,cut<t ∧ guide d t=true ∧ recording p s t=false := by
  let u := payload Track.Latch.Fixed.P (Track.Latch.Fixed.word p s)
  have e (i : Int) (l : (↑(8+u.length:Nat):Int)≤i) : (fixedBoard p s).x i=false := by
    dsimp only [fixedBoard,board,image]
    exact tail u _ (by omega)
  obtain ⟨t,c,r,a,b⟩ := distinct (Entry.periodic d h) (Bare.varied d h) (by decide) e cut
  exact ⟨t,c,by rw [guide,decide_eq_true r,a];rfl,b⟩

theorem limit (t : Nat) (a : guide (Startup.pad p s) t=true) (b : recording p s t=false) :
    Entry.border p s≤horizon t := by
  apply Classical.byContradiction
  intro no
  have z : site t+(t:Int)<↑(Entry.border p s) := by unfold horizon at no;omega
  rw [guide,Bool.and_eq_true] at a
  have h : recording p s t=trace (reference (Startup.pad p s)) t := Entry.common _ _ t _ z
  rw [a.2,b] at h
  contradiction

theorem certified (a b : Nat)
    (ha : guide 2 a=true) (la : recording p s a=false)
    (hb : guide 6 b=true) (lb : recording p s b=false) :
    Entry.border p s≤horizon a+horizon b := by
  rcases Startup.either p s with e|e
  · have v := limit p s a (by rw [e];exact ha) la
    omega
  have v := limit p s b (by rw [e];exact hb) lb
  omega

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader.Needle
