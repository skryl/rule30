import Rule30.HiddenTileBufferEffect

/-! Separate raw data and enable bits give an alternating OR and
AND expression of arbitrary depth. Neither bit has to be combined
with its partner in the encoder. -/
namespace Rule30.HiddenTile.Buffer
open Ruler (frame)
open Register (detector)

def raw (p : Bool × Bool) : Command := ⟨p.1,!p.2⟩
def program := code (encode raw)
def formula (e : Bool) : Digits → Bool
  | [] => e
  | (a,b)::ds => formula ((e || a) && b) ds

theorem evaluation (ds : Digits) (e : Bool) : applyAll e (ds.map raw)=formula e ds := by
  induction ds generalizing e with
  | nil => rfl
  | cons p ds ih =>
    obtain ⟨a,b⟩ := p
    rw [List.map_cons,applyAll,ih,formula]
    cases b <;> cases a <;> cases e <;> rfl

theorem computes (ds : Digits) (t : Nat) :
    detector.fires (run (program.row (wire ds)) t) ↔
      t=read ds.length ∧ formula false ds=true := by
  rw [program,correct,encoded,List.length_map,evaluation]

theorem gate (as ds : Digits) (a b : Bool) :
    let x := program.row (wire (as++(a,b)::ds))
    let t := tickAt (as.map raw)
    let j := siteAt (as.map raw) (ds.map raw)
    run x t j=(formula false as || a) ∧ run x (t+48) (j-17)=((formula false as || a) && b) := by
  dsimp only
  have h := initial (encode raw) (wire (as++(a,b)::ds))
  rw [encoded,List.map_append,List.map_cons] at h
  have q := h.exposed
  rw [evaluation] at q
  rw [tickAt,show duration (as.map raw).length+782+48=duration (as.map raw).length+830 by omega]
  refine ⟨q.1,?_⟩
  rw [program,q.2]
  cases formula false as <;> cases a <;> cases b <;> rfl

def block (b : Bool) := Balance.image 0 (Pace.packet b)

theorem Ready.block {x y : Row} {j : Int} {e : Bool} {a : Command} (h : Ready x j e a y) :
    Strip x (j-828) 828 (block a.data) := by
  have c := h.carry.2
  unfold line at c
  have g := Balance.strip c
  rw [(Pace.sizes a.data).1] at g
  exact g

theorem replacement {x z y : Row} {j : Int} {e a b : Bool}
    (p : Ready x j e (raw (a,b)) y) (q : Ready z j e (raw (false,b)) y)
    (i : Int) (h : i<j) :
    x i=if j-828≤i then (block a).testBit (i-(j-828)).toNat else z i := by
  split
  · have u := p.block (i-(j-828)).toNat (by omega)
    rwa [show j-828+↑(i-(j-828)).toNat=i by omega] at u
  rename_i g
  by_cases s : i<j-906
  · rw [p.2 _ h,q.2 _ h,paint,paint,if_pos s,if_pos s]
    rfl
  have same {w : Row} {u : Bool} (f : Ready w j e (raw (u,b)) y) :
      w i=(Pace.body .middle 0).testBit (i-(j-906)).toNat := by
    have l := f.carry.2
    unfold line at l
    have r := l.endOf
    rw [(Pace.sizes _).1] at r
    have v := r.phase_eq (q:=0) (by rw [Nat.zero_add];exact (Pace.sizes _).2.2)
    have k := v.1 (i-(j-906)).toNat (by change _<78;omega)
    rwa [show j-↑(828:Nat)-↑(Pace.span .middle)+↑(i-(j-906)).toNat=i by
      change j-↑(828:Nat)-↑(78:Nat)+_=i;omega] at k
  exact (same p).trans (same q).symm

theorem separate {x z y : Row} {j : Int} {e a b : Bool}
    (p : Ready x j e (raw (a,b)) y) (q : Ready z j e (raw (a,false)) y)
    (i : Int) (lo : j-906≤i) (hi : i<j) : x i=z i := by
  rw [p.2 _ hi,q.2 _ hi,paint,paint,if_neg (by omega),if_neg (by omega)]
  rfl

end Rule30.HiddenTile.Buffer
