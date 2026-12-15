import Rule30.CyclicScanAlarm

/-! Each unconsumed record is a genuine pair of circulating storage
packets. The clock continues long enough for the two stationary reads
and both subsequent reactions. The crossing date includes the accumulated
170-tick delay per earlier high letter. -/
namespace Rule30.CyclicScan
open HiddenTile HiddenTile.Pace HiddenTile.Pace.Piece
open Ruler (frame)
set_option Elab.async false

/-- Time and moving coordinate of the activating pulse. -/
def entry (m : Nat) (u : Input) := 68+2142*m+12155*u.length+170*high u
def east (m i : Nat) : Int := 90-221*↑m-14076*↑i
def time (m i : Nat) := 221*m+14076*i+573
def stock (v : Input) := path (records v) ++ (Balance.blanks 17 ++ Balance.tail)

theorem pathSize (m : Nat) (u : Input) :
    width (path (front m u))=2484*m+14076*u.length ∧
    68+ticks (path (front m u))=entry m u ∧ offset (path (front m u))%17=0 := by
  have h := complete (path (front m u))
  rw [Pace.length,duration,(mounted m u).1,(mounted m u).2]
  rw [duration,(mounted m u).1,(mounted m u).2] at h
  unfold entry;omega

theorem divide (u v : Input) :
    pieces (u++v)=path (front (u++v).length u) ++ stock v := by
  unfold pieces runway tracks media front records stock
  rw [List.flatMap_append,←List.append_assoc (guard _) _ _,Balance.path_append]
  simp only [List.append_assoc,records]

theorem waiting (u v : Input) (t : Nat) (l : t<entry (u++v).length u) :
    Cold (frame (raw (u++v)) t) (east (u++v).length u.length) t (stock v) := by
  have q := installed (u++v)
  rw [divide u v] at q
  have a := pathSize (u++v).length u
  obtain ⟨j,p,r,h,e,_,f⟩ := q.slice t (by omega)
  have d := h.endOf
  rw [show j-↑(width r)=east (u++v).length u.length by unfold launch east at *;omega] at d
  exact d.phase_eq (by omega)

theorem clearance (m i : Nat) (l : i<m) :
    time m i+516<68+2142*m+12155*i := by unfold time;omega

def stamp (b : Bool) (p : Nat) := Balance.image p (packet b)

theorem two {x : Row} {j : Int} {t p : Nat} {r : Pair} {v : Input}
    (c : Cold x j t (stock (r::v))) (a : t%17=p%17) :
    Strip x (j-828) 828 (stamp r.1 p) ∧ Strip x (j-1656) 828 (stamp r.2 p) := by
  have z := c.phase_eq a
  rw [stock,records,List.flatMap_cons,record,List.cons_append,List.cons_append,
    path,path,List.append_assoc] at z
  have f := Balance.strip z
  have g := z.endOf
  rw [List.append_assoc] at g
  have g' := g.phase_eq (q:=p) (by have := (Pace.sizes r.1).2.2;omega)
  have y := Balance.strip g'
  rw [(Pace.sizes _).1] at f
  rw [(Pace.sizes _).1,(Pace.sizes _).1,show j-↑(828:Nat)-↑(828:Nat)=j-1656 by omega] at y
  exact ⟨f,y⟩

theorem pending (u v : Input) (r : Pair) (t p : Nat)
    (l : t≤time (u++r::v).length u.length+516) (phase : t%17=p%17) :
    let w := u++r::v
    let j := east w.length u.length
    Strip (frame (board w) t) (j-828) 828 (stamp r.1 p) ∧
      Strip (frame (board w) t) (j-1656) 828 (stamp r.2 p) := by
  have c := clearance (u++r::v).length u.length (by simp)
  have z := waiting u (r::v) t (by unfold entry;omega)
  have h := two z phase
  have b : port (u++r::v).length≤east (u++r::v).length u.length-1656 := by
    unfold port deadline east
    simp only [List.length_append,List.length_cons]
    omega
  constructor
  · intro i hi
    rw [upper _ _ _ (by omega)]
    exact h.1 i hi
  intro i hi
  rw [upper _ _ _ (by omega)]
  exact h.2 i hi

theorem crossed (u v : Input) :
    let w := u++v
    let t := entry w.length u
    let j := east w.length u.length
    Strip (frame (board w) t) j 13 mark ∧
    Cold (frame (raw w) t) j 0 (stock v) := by
  have p := installed (u++v)
  rw [divide u v] at p
  have e := p.travel
  have q := pathSize (u++v).length u
  rw [q.2.1,q.1,show launch (u++v).length-↑(2484*(u++v).length+14076*u.length)=
    east (u++v).length u.length by unfold launch east;omega] at e
  refine ⟨?_,e.1⟩
  intro i hi
  rw [upper _ _ _ (by
    unfold port deadline east
    simp only [List.length_append]
    omega)]
  exact e.word i hi

end Rule30.CyclicScan
