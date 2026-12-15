import Rule30.CompassBellCrestSelectorCarryRoute

namespace Rule30.HiddenTile.Selector.Cascade
open Ruler (frame)

variable (x y : Row) (w : List Bool)

theorem before (u : Tape) (t : Nat) :
    ∀ i,i+2*↑t<(-19:Int) → frame (attach x u) t i=frame (attach y u) t i := by
  induction t with
  | zero =>
    intro i h
    rw [Ruler.origin,Ruler.origin,attach,attach,if_pos (by omega),if_pos (by omega)]
  | succ t ih =>
    intro i h
    rw [advance,advance,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

theorem literal (u : Tape) (k : Nat) (e : u.length=2^k) (p : date w 0<u.length)
    (r : state x u (date w 0)≠state y u (date w 0)) :
    result (attach x u) w u.length≠result (attach y u) w u.length := by
  have l := before x y u (date w 0) (ray u.length) (by unfold ray;omega)
  rw [inspect x _ _ _ e,inspect y _ _ _ e,l] at r
  rw [sight,sight,show date w u.length=date w 0+u.length by unfold date;omega]
  intro h
  rw [h] at r
  exact r rfl

def path (v : List Bool) := route x y (date w 0) [] v

theorem length_path (v : List Bool) :
    (path x y w v).length=v.length ∧ (path x y w v).map Prod.snd=v := by
  have h := complete x y (date w 0) [] v
  simpa only [List.length_nil,Nat.zero_add,List.map_nil,List.nil_append,path] using And.symm h

theorem holds (v z : List Bool) (k : Nat) (e : v.length=2^k) (p : date w 0<v.length)
    (r : result (attach x []) w 0≠result (attach y []) w 0) :
    let u := path x y w (v++z)
    result (attach x u) w v.length≠result (attach y u) w v.length := by
  rw [sight,sight] at r
  have l := (length_path x y w v).1
  have h := literal x y w (path x y w v) k (l.trans e) (by omega)
    (stays x y (date w 0) [] v r)
  obtain ⟨q,g⟩ := suffix x y (date w 0) (path x y w v) z
  have s : path x y w (v++z)=path x y w v++q := (append _ _ _ _ _ _).trans g
  dsimp only
  rw [s,←l,earlier,earlier]
  exact h

def program (a : Bool) (v : List Bool) :=
  path (purpose true a w) (purpose false a w) w v

theorem all_dates (a : Bool) (v z : List Bool) (k : Nat) (c : v.length=2^k)
    (p : arrival w+44<v.length) (e : a≠pick w) :
    let q := program w a (v++z)
    result (board true a (!a) false true q w) w v.length≠
      result (board false a (!a) false true q w) w v.length := by
  have h : result (board true a (!a) false true [] w) w 0≠
      result (board false a (!a) false true [] w) w 0 := by
    rw [hot,cold]
    exact (show ∀ a b : Bool,a≠b → (a ^^ b)≠false by decide) _ _ e
  rw [encoded,encoded] at h
  dsimp only [program]
  rw [encoded,encoded]
  exact holds (purpose true a w) (purpose false a w) w v z k c p h

end Rule30.HiddenTile.Selector.Cascade
