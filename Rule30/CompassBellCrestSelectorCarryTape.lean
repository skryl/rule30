import Rule30.CompassBellCrestSelectorCarryCube

namespace Rule30.HiddenTile.Selector.Cascade
open Ruler (frame)

def zero (v : List Bool) : Tape := v.map (fun f => (false,f))

/-- Vary the first field of every command after u, holding all second
fields fixed by v. The aggregate is the XOR of the ordinary results. -/
def aggregate (x : Row) (u : Tape) : List Bool → Signal
  | [] => trace (attach x u) (ray u.length)
  | f::v => add (aggregate x (u++[(false,f)]) v) (aggregate x (u++[(true,f)]) v)

theorem toggle_high (x : Row) (u v : Tape) (b : Bool) :
    attach x (u++(true,b)::v)=toggle (attach x (u++(false,b)::v)) (ray u.length-1) := by
  funext i
  rw [toggle]
  by_cases f : i=ray u.length-1
  · rw [if_pos f,f,(command x u v true b).2,(command x u v false b).2]
    cases b <;> rfl
  rw [if_neg f]
  by_cases g : i=ray u.length-2
  · rw [g,(command x u v true b).1,(command x u v false b).1]
  by_cases r : i<ray u.length-2
  · exact retained _ _ _ _ _ _ _ _ r
  exact common x u _ _ _ (by omega)

theorem aligned (x : Row) (u : Tape) (v : List Bool) :
    aggregate x u v=cube (attach x (u++zero v)) (ray u.length) v.length := by
  induction v generalizing u with
  | nil => rw [aggregate,zero,List.map_nil,List.append_nil,List.length_nil,cube]
  | cons f v ih =>
    rw [aggregate,ih,ih]
    simp only [List.length_cons,List.length_nil,Nat.zero_add,List.length_append,List.length_singleton,List.append_assoc,
      List.singleton_append,step]
    rw [toggle_high,cube]
    rfl

theorem aggregate_exact (x : Row) (u : Tape) (v : List Bool) (k t : Nat) (c : v.length=2^k)
    (h : t<v.length) :
    aggregate x u v (t+v.length)=(!frame (attach x u) t (ray u.length)) := by
  have p := common x u (zero v) []
  rw [List.append_nil] at p
  rw [aligned,c,response _ _ _ _ (by omega),p.later _ _ (by omega)]

theorem taken (x : Row) (w : List Bool) (u : Tape) (v : List Bool) (k : Nat)
    (c : v.length=2^k) (h : date w u.length<v.length) :
    aggregate x u v (date w (u.length+v.length))=(!result (attach x u) w u.length) := by
  rw [sight,show date w (u.length+v.length)=date w u.length+v.length by unfold date;omega]
  exact aggregate_exact _ _ _ _ _ c h

theorem encoded_answer (a b c d : Bool) (w v : List Bool) (k : Nat)
    (csize : v.length=2^k) (h : arrival w+44<v.length) :
    aggregate (Next.board true a b c d w) [] v (arrival w+44+v.length)=
      (!(action c d (action a b (pick w)))) := by
  have p := start a b c d [] w
  rw [encoded] at p
  rw [←p]
  simpa only [List.length_nil,Nat.zero_add,date] using taken (Next.board true a b c d w) w [] v k csize h

end Rule30.HiddenTile.Selector.Cascade
