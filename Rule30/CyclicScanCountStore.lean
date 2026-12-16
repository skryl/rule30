import Rule30.CyclicScanCountRange

/-! Cut the tenfold payload of an arbitrary Balance installation across the boundary of two consecutive input positions. The last and first copies are available as one adjacent pair. -/
namespace Rule30.CyclicScan.Count
open HiddenTile HiddenTile.Pace HiddenTile.Pace.Piece
open Ruler (frame)
set_option Elab.async false

def top (n i : Nat) : Int := 90+1140*↑n-828*↑(10*i+9 : Nat)

theorem separate (r : Nat) (u v : List Bool) (p : Pair) :
    ∃ tail, Balance.pieces r (u++p.1::p.2::v)=
      path (Balance.ten u++List.replicate 9 p.1) ++ (packet p.1++(packet p.2++tail)) := by
  refine ⟨path (List.replicate 9 p.2++Balance.ten v) ++
    (Balance.blanks (17*r)++Balance.tail),?_⟩
  unfold Balance.pieces Balance.line Balance.part Balance.payload Balance.ten
  rw [List.flatMap_append,List.flatMap_cons,List.flatMap_cons,
    show List.replicate 10 p.1=List.replicate 9 p.1++[p.1] by rfl,
    show List.replicate 10 p.2=p.2::List.replicate 9 p.2 by rfl]
  simp only [List.append_assoc,List.singleton_append,List.cons_append,
    Balance.path_append,path,List.nil_append]

theorem reserve (r : Nat) (u v : List Bool) (p : Pair) (t q : Nat)
    (ht : t<68+714*(10*u.length+9)) (ph : t%17=q%17) :
    let l := u++p.1::p.2::v
    let j := top l.length u.length
    Strip (frame ((Balance.code r).row l) t) (j-828) 828 (stamp p.1 q) ∧
    Strip (frame ((Balance.code r).row l) t) (j-1656) 828 (stamp p.2 q) := by
  let l := u++p.1::p.2::v
  let j := top l.length u.length
  have e := Balance.installed r l
  obtain ⟨tail,h⟩ := separate r u v p
  rw [show Balance.pieces r l=_ from h] at e
  let w := Balance.ten u++List.replicate 9 p.1
  have a : w.length=10*u.length+9 := by
    unfold w
    rw [List.length_append,(Balance.ten_size _).1,List.length_replicate]
  have d : (Balance.ten u++List.replicate 9 p.1).length=10*u.length+9 := a
  obtain ⟨k,b,s,c,f,_,g⟩ := e.slice t (by rw [duration,d];omega)
  have z := c.endOf
  rw [Pace.length,d] at f
  rw [show k-↑(Pace.width s)=j by
    unfold j top;unfold Balance.launch Balance.port Balance.time at f;omega] at z
  have y := complete (path w)
  rw [duration] at y
  change (b+offset s)%17=(t+offset (path w))%17 at g
  have zh := z.phase_eq (q:=q) (by omega)
  have A := Balance.strip zh
  have B := Balance.strip (zh.endOf.phase_eq (q:=q) (by have := (Pace.sizes p.1).2.2;omega))
  rw [(Pace.sizes _).1] at A
  rw [(Pace.sizes _).1,(Pace.sizes _).1,show j-↑(828:Nat)-↑(828:Nat)=j-1656 by omega] at B
  have m : Balance.port r l.length≤j-1656 := by
    unfold j top Balance.port Balance.time l
    simp only [List.length_append,List.length_cons];omega
  change Strip (frame ((Balance.code r).row l) t) (j-828) 828 (stamp p.1 q) ∧
    Strip (frame ((Balance.code r).row l) t) (j-1656) 828 (stamp p.2 q)
  rw [Balance.encoded]
  constructor <;> intro i hi <;> rw [Balance.upper _ _ _ _ (by omega)]
  · exact A i hi
  exact B i hi

end Rule30.CyclicScan.Count
