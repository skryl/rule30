import Rule30.PentaTollEastStrikeGridFifoCadenceDropClock

/-! An unknown-cutoff listener can read any specified cell on the
western side of the remaining diagonal. This includes every stationary
cell from a logarithmic delay onward. Each answer uses one raw bit in
addition to the two timing words. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader.Drop
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 1400

def date (d t : Nat) := 2^(power d+1)+t%2^(d+1)
def request (i : Int) (t : Nat) := date ((t:Int)-i).toNat t

theorem appointment (d t : Nat) : depth (date d t)=d := by
  have a := (inside d).2.2
  have b := (inside (d+1)).2.1
  rw [growth] at b
  have z : t%2^(d+1)<base d := Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
    (Nat.pow_le_pow_right (by decide) (by unfold power;omega))
  rw [date,Nat.pow_succ,←base]
  exact current _ _ (by omega) (by omega)

theorem physical (y : Row) (blank : ∀i : Int,0<i → y i=false) (d t : Nat) :
    trace y (date d t)=run y t ((t:Int)-d) := by
  rw [trace,Needle.sample,move,appointment,Ruler.frame,
    show -(d:Int)+↑(date d t)=(↑(date d t):Int)-↑d by omega,date,
    revisit _ blank _ _ _ (by unfold power;omega)]
  simpa only [Cascade.frame,Int.zero_add] using Glide.periodic y blank d t

theorem late (y : Row) (blank : ∀i : Int,0<i → y i=false) (cut : Nat)
    (i : Int) (t : Nat) (h : i+↑cut.log2≤t) :
    cut<request i t ∧ trace y (request i t)=run y t i := by
  have g : cut<2^(power ((t:Int)-i).toNat+1) := Nat.lt_of_lt_of_le Nat.lt_log2_self
    (Nat.pow_le_pow_right (by decide) (by unfold power;omega))
  exact ⟨by dsimp only [request,date];omega,
    by rw [request,physical y blank,show (t:Int)-↑((t:Int)-i).toNat=i by omega]⟩

def monitor (go : Nat → Word → Bool) (v : Word) :=
  (List.range v.length).any fun a =>
    (List.range v.length).any fun b =>
      decide (a<b) && spotted v a && spotted v b && go (start a b) v

theorem understood (x : Row) (cut t : Nat) (go : Nat → Word → Bool)
    (h : monitor go (segment (trace x) cut t)=true) :
    go cut (segment (trace x) cut t)=true := by
  simp only [monitor,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨i,_,j,_,⟨⟨r,f⟩,w⟩,o⟩ := h
  rwa [origin r f w] at o

theorem eventual {x : Row} (g : initial gate x) (h cut : Nat)
    (blank : ∀j : Int,0<j → Glide.translated x h j=false)
    (go : Nat → Word → Bool)
    (a : ∃u,∀t,u≤t → go cut (segment (trace (Glide.translated x h)) cut t)=true) :
    ∃u,∀t,u≤t → monitor go (segment (trace (Glide.translated x h)) cut t)=true := by
  obtain ⟨u,r⟩ := a
  obtain ⟨i,j,k,f,b⟩ := pair g h cut blank
  refine ⟨u+k,?_⟩
  intro t l
  obtain ⟨v,q,p⟩ := b t (by omega)
  simp only [monitor,List.any_eq_true,Bool.and_eq_true,List.mem_range,segmentLength,
    decide_eq_true_eq]
  exact ⟨i,by omega,j,v,⟨⟨f,q⟩,p⟩,by rw [origin f q p];exact r t (by omega)⟩

def locate (i : Int) (t : Nat) (b : Bool) (cut : Nat) (v : Word) :=
  decide (i+↑cut.log2≤t ∧ request i t<cut+v.length) && (play v (request i t-cut)==b)
def bit (i : Int) (t : Nat) (b : Bool) := monitor (locate i t b)

theorem spacetime {x : Row} (g : initial gate x) (h cut : Nat)
    (blank : ∀j : Int,0<j → Glide.translated x h j=false)
    (i : Int) (t : Nat) (b : Bool) :
    (∃u,bit i t b (segment (trace (Glide.translated x h)) cut u)=true) ↔
      i+↑cut.log2≤t ∧ run (Glide.translated x h) t i=b := by
  constructor
  · rintro ⟨u,a⟩
    have y := understood _ cut u (locate i t b) a
    simp only [locate,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,segmentLength] at y
    obtain ⟨v,e⟩ := late _ blank cut i t y.1.1
    exact ⟨y.1.1,((segmentAt _ _ _ _ (Nat.le_of_lt v) y.1.2).trans e).symm.trans y.2⟩
  rintro ⟨l,d⟩
  suffices ∃m,∀u,m≤u →
      bit i t b (segment (trace (Glide.translated x h)) cut u)=true by
    obtain ⟨u,f⟩ := this
    exact ⟨u,f u (Nat.le_refl _)⟩
  apply eventual g h cut blank (locate i t b)
  obtain ⟨v,e⟩ := late _ blank cut i t l
  refine ⟨request i t+1,?_⟩
  intro u y
  simp only [locate,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,segmentLength]
  exact ⟨⟨l,by omega⟩,(segmentAt _ _ _ _ (Nat.le_of_lt v) (by omega)).trans (e.trans d)⟩

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader.Drop
