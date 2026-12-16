import Rule30.HiddenTileHollyFourFifoStream

/-! The equality selector reads all four slots after a finite
instruction list. Its matched state drives the ordinary Holly clock.
For up to 25 instructions we rule out every early detector start. -/
namespace Rule30.HiddenTile.Holly.Home.Four.Fifo
open Recurrent (frame)
open Fir (view view_run)
open Birch (Returns Exterior)

def ticks (p : List Op) := 650*p.length+273
def origin (p : List Op) : Int := 300*↑p.length+126
def control (p : List Op) (v : Nibble) :=
  carryList p (test (code v) (Tally.deck quiet 0))
def Prepared (x : Row) (p : List Op) (u v : Nibble) :=
  Held (view x (origin p)) (control p v) u
def seed (p : List Op) (u v : Nibble) :=
  fun j => loadAt (code u) (control p v) (j-origin p)

variable {x : Row} {p : List Op} {t : Nat} {u v : Nibble}

theorem begin (p : List Op) (u v : Nibble) : Prepared (seed p u v) p u v := by
  unfold Prepared Held
  have e : view (seed p u v) (origin p)=loadAt (code u) (control p v) := by
    funext j;rw [view,seed,show origin p+j-origin p=j by omega]
  rw [e]
  exact loaded _ _

theorem answerCode (i j : Nibble) : answer (code i) (code j)=answer i j := by
  decide +revert +kernel

theorem Prepared.result (g : Prepared x p u v) :
    Tally.Ready (run x (ticks p)) quiet 0 (answer (execute p u) v) := by
  have a := select (j:=code v) (y:=Tally.deck quiet 0)
    (program (p:=p) (y:=test (code v) (Tally.deck quiet 0)) g)
  have e : frame (visit (view x (origin p)) p.length) 21=run x (ticks p) := by
    funext j;rw [visit,←Recurrent.frame_add,frame,view_run,view,origin,ticks];congr 1 <;> omega
  rw [e,answerCode] at a
  exact a

theorem Prepared.after (g : Prepared x p u v) (t : Nat) :
    found x (ticks p+t) ↔ execute p u=v ∧ ∃k,t=anchor k := by
  have e : found x (ticks p+t) ↔ found (run x (ticks p)) t := by
    simp only [found,Nat.add_assoc,run_add]
  rw [e,g.result.vertical]
  by_cases a : execute p u=v <;> simp [still,answer,a]

theorem Prepared.pre (g : Prepared x p u v) (l : p.length≤25) (a : t<ticks p)
    (h : found x t) : False := by
  let d := ticks p+965-t
  have e : t+d=ticks p+965 := by unfold d;omega
  have b : d≤17745 := by unfold d ticks;omega
  apply conflict (label (answer (execute p u) v)) (d:=d) (by omega)
  · intro j
    rw [←h _ (by omega),←Nat.add_assoc,e,Nat.add_assoc,run_add]
    exact g.result.hears 0 _ (by omega)
  intro _
  rw [←h _ (by omega),show t+(d-63)=ticks p+902 by omega,run_add]
  exact g.result.round.blank

theorem Prepared.vertical (g : Prepared x p u v) (l : p.length≤25) (t : Nat) :
    found x t ↔ execute p u=v ∧ ∃k,t=ticks p+anchor k := by
  by_cases r : t<ticks p
  · exact ⟨fun h => (g.pre l r h).elim,fun ⟨_,_,e⟩ => by omega⟩
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt r)
  simp only [g.after,Nat.add_left_cancel_iff]

theorem Prepared.spatial (g : Prepared x p u v) (l : p.length≤25) (t : Nat) :
    detector.fires (run x t) ↔ execute p u=v ∧ ∃k,t=ticks p+anchor k := by
  constructor
  · intro h;exact (g.vertical l t).mp (confirmed h)
  rintro ⟨a,k,rfl⟩
  rw [run_add,g.result.spatial]
  exact ⟨k,rfl,by rw [still,answer,if_pos a]⟩

theorem Prepared.forever (g : Prepared x p u v) (h : execute p u≠v) (t : Nat) :
    run x (ticks p+(t+period)) sensor=run x (ticks p+t) sensor := by
  rw [run_add x (ticks p) (t+period),run_add x (ticks p) t]
  have z := g.result.forever (k:=1) ⟨by decide,fun _ _ => rfl⟩
    (fun a => by rw [still,answer,if_neg h];decide) t
  rwa [Nat.mul_one] at z

theorem Prepared.returns (g : Prepared x p u v) : Returns x (ticks p) period := by
  have h : Tally.Repeats quiet 0 1 := ⟨by decide,fun _ _ => rfl⟩
  have a := g.result.after 1
  rw [still,orbit,Nat.mul_one] at a
  let z := answer (execute p u) v
  have b : Tally.Ready (run (run x (ticks p)) period) quiet 0 z := by
    rw [Tally.Ready,←h.same];exact a
  intro j l
  rw [run_add]
  by_cases r : j<0
  · exact (b.base j r).trans (g.result.base j r).symm
  have pos : 0<width (entry z) := (by decide : ∀i : Value,0<width (entry i)) _
  rw [show j=0 by omega]
  exact (b.word 0 pos).symm.trans (g.result.word 0 pos)

theorem common (p : List Op) (v : Nibble) :
    ∃a d,0<d ∧ Exterior (seed p 0 v) a d ∧
      ∀u,Prepared (seed p u v) p u v ∧
      (∀j,j<origin p → seed p u v j=seed p 0 v j) ∧
      ∀j,origin p+30≤j → seed p u v j=false := by
  obtain ⟨a,d,l,_,e⟩ := (begin p 0 v).returns.exterior (by decide)
  refine ⟨a,d,l,e,fun u => ⟨begin p u v,?_,?_⟩⟩
  · intro j h;rw [seed,seed,loadAt,loadAt,if_pos (by omega),if_pos (by omega)]
  intro j m
  rw [seed,loadAt,if_neg (by omega)]
  have a : shell (code u)<2^30 := (by decide : ∀i : Nibble,shell i<2^30) _
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a (Nat.pow_le_pow_right (by decide) (by omega)))

end Rule30.HiddenTile.Holly.Home.Four.Fifo
