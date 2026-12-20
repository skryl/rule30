import Rule30.TrackSpoolDuoPathHit

/-! An arbitrary slot boundary, on either strip, exposes the
changed pair under a one-cell intervention in the preceding
prefix. This applies in particular to the separator slot. -/
namespace Rule30.TrackSpool.Duo.Twins.Path.Hit
open DoubleRelay.Bobbin Track
open HiddenTile.Ivy.Fifo (Word)
open Weave.Counter (Program)
open Quad (Q code token)
open Quad.Cut (Changed)
open Cross (cross)
set_option Elab.async false
set_option maxHeartbeats 450000

variable {n : Nat} (p : Program (Fin n)) (q : Fin n)
    (g : Bool) (v : Tape n)

def header :=
  if g then Quad.lead false ++ (record p q false v ++ separator) else Quad.lead false

theorem shape : ∃w,patch p q v=header p q g v ++ (record p q g v ++ w) := by
  cases g
  · exact ⟨separator ++ record p q true v,rfl⟩
  exact ⟨[],by simp [patch,header,content,List.append_assoc]⟩

theorem entrance : (cross Quad.east (header p q g v)).1=code zero := by
  cases g
  · exact (Quad.start false).2
  rw [header,if_pos rfl,Cross.join]
  dsimp only
  rw [(Quad.start false).2]
  exact Quad.combine (carryOut _ _ _ _ _) (reset _)

theorem anchor (z : Int) : atStrip p q g z v.length=z-↑(header p q g v).length := by
  cases g
  · rfl
  rw [atStrip,if_pos rfl,header,if_pos rfl,List.length_append,List.length_append,record,total,
    (Quad.start _).1,show separator.length=53 from rfl,secondAt,Duo.finish]
  omega

theorem starts (t : Sym (Cell n)) : ∃b w,record p q g (t::v)=token b ++ w := by
  have l : 0<(Twin.symbols n).B/2 := by have := (Twin.symbols n).base;omega
  obtain ⟨h,r⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt l)
  have d : ∃j js,List.range ((Twin.symbols n).B/2)=j::js := by
    have y : List.range ((Twin.symbols n).B/2)≠[] := by rw [r];simp
    exact List.exists_cons_of_ne_nil y
  obtain ⟨j,js,a⟩ := d
  have k : 0<radius p q := by unfold radius;omega
  obtain ⟨r,e⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt k)
  rw [record,strip,List.flatMap_cons,unit,field,a,List.flatMap_cons]
  generalize decide ((Twin.symbols n).place t=j)=b
  rw [segment,e,Cross.fill,Quad.tile,Cross.fill,Quad.pair]
  simp only [List.append_assoc]
  exact ⟨_,_,rfl⟩

theorem window (l : Tape n) (t : Sym (Cell n)) :
    let w := l++t::v
    ∃b y,patch p q w=(header p q g w ++ (record p q g l ++ token b)) ++ y := by
  obtain ⟨s,h⟩ := shape p q g (l++t::v)
  obtain ⟨b,y,e⟩ := starts p q g v t
  have k : record p q g (l++t::v)=record p q g l++record p q g (t::v) := by
    rw [record,strip,List.flatMap_append];rfl
  exact ⟨b,y++s,by rw [h,k,e];simp only [List.append_assoc]⟩

def trial (x : Row) (z : Int) (i : Nat) :=
  Strike.edited x z (extent p q v.length+1) ((header p q g v).length+i)

variable {p q g v} {l : Tape n} {t : Sym (Cell n)}
    {x : Row} {z : Int} {i : Nat}

theorem read (d : Ready p q x z (l++t::v))
    (k : Changed true zero (record p q g l) i (scan (gateAt p q g) zero l))
    (h : i<(record p q g l).length) :
    let w := l++t::v
    let y := trial p q g w x z i
    pins y (seam p q g z w.length l.length+↑(date p q w.length 2))=
      Pair.changed (scan (gateAt p q g) zero l) := by
  let w := l++t::v
  obtain ⟨b,a,e⟩ := window p q g v l t
  have f := d.layout
  have l₀ := measure p q w
  rw [e,List.length_append,Cross.collect] at f
  rw [e,List.length_append] at l₀
  have c := (List.append_inj f (Cross.length _ _ _ _)).1
  have j := contact d.east c (e:=extent p q w.length+1) (by omega)
    (entrance p q g w) (carryOut _ _ _ _ _) k h
  rw [record,total] at j
  simp only [trial,seam,Duo.finish,anchor p q g (l++t::v)]
  exact j

end Rule30.TrackSpool.Duo.Twins.Path.Hit
