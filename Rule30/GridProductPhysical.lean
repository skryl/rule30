import Rule30.GridProductOverlap

/-!
A second, physical gate description. At every three-tick handoff
the previous result is still at site 1. Three other live cells set
polarities and select which of sites 0 and -1 supplies a second
operand. Site -2 is the target. All eight triples may be substituted
at these three sites while every other cell stays fixed.
-/
namespace Rule30.Grid.Product

def polarities (u v r : Bool) : Mask :=
  match u,v with
  | false,false => ⟨!r,!r,true⟩
  | true,false => ⟨!r,true,!r⟩
  | false,true => ⟨!r,false,true⟩
  | true,true => ⟨r,false,r⟩

def chosen (x : Row) := x (-↑(offset x))
def spare (x : Row) := x (↑(offset x)-1)
def mode (x : Row) := polarities (x 2) (x 3 || x 4) (spare x)

def rewriteCells (x : Row) (a b c : Bool) : Row := fun i =>
  if i=1 then a else if i= -↑(offset x) then b else if i= -2 then c else x i

theorem table (u v a b c d : Bool) :
    gate u v a b c d =
      applyGate (polarities u v (if u=v then b else c)) a (if u=v then c else b) d := by
  exact (show ∀ u v a b c d : Bool,
    gate u v a b c d =
      applyGate (polarities u v (if u=v then b else c)) a (if u=v then c else b) d
    by decide) _ _ _ _ _ _

theorem live (x : Row) :
    run x 3 1=applyGate (mode x) (x 1) (chosen x) (x (-2)) := by
  rw [third,table,mode,chosen,spare,offset,select]
  split <;> rfl

theorem cells (x : Row) (a b c : Bool) :
    let y := rewriteCells x a b c
    y 1=a ∧ chosen y=b ∧ y (-2)=c ∧ offset y=offset x ∧ mode y=mode x ∧
    ∀ i,i≠1 → i≠ -↑(offset x) → i≠ -2 → y i=x i := by
  let y := rewriteCells x a b c
  have u := offset_bound x
  have g (i : Int) (l : i≠1) (p : i≠ -↑(offset x)) (r : i≠ -2) : y i=x i := by
    rw [show y=rewriteCells x a b c from rfl,rewriteCells,if_neg l,if_neg p,if_neg r]
  have f (i : Int) (l : 2≤i) : y i=x i := g _ (by omega) (by omega) (by omega)
  have e : offset y=offset x := by
    rw [offset,offset,f _ (by omega),f _ (by omega),f _ (by omega)]
  refine ⟨rfl,?_,?_,e,?_,g⟩
  · change chosen y=b
    rw [chosen,e]
    simp [y,rewriteCells,show -↑(offset x)≠(1:Int) by omega]
  · dsimp only
    rw [rewriteCells,if_neg (by omega),if_neg (by omega),if_pos rfl]
  change mode y=mode x
  rw [mode,mode,f _ (by omega),f _ (by omega),f _ (by omega),spare,spare,e,
    g _ (by omega) (by omega) (by omega)]

theorem writes (x : Row) (a b c : Bool) :
    run (rewriteCells x a b c) 3 1=applyGate (mode x) a b c := by
  obtain ⟨f,g,h,_,q,_⟩ := cells x a b c
  rw [live,q,f,g,h]

theorem actual (x : Row) :
    rewriteCells x (x 1) (chosen x) (x (-2))=x := by
  funext i
  unfold rewriteCells chosen
  split
  · next e => rw [e]
  split
  · next e => rw [e]
  split
  · next e => rw [e]
  rfl

theorem action (s : Mask) (a b c : Bool) :
    applyGate s (!a) b c=(applyGate s a b c ^^ (b ^^ s.right)) := by
  have f : ∀ u v w a b c : Bool,
      applyGate ⟨u,v,w⟩ (!a) b c=(applyGate ⟨u,v,w⟩ a b c ^^ (b ^^ v)) := by decide
  exact f s.left s.right s.target a b c

theorem physical_product (x : Row) (a b c : Bool) :
    (run (rewriteCells x a b c) 3 1 ^^ run (rewriteCells x (!a) b c) 3 1 ^^
     run (rewriteCells x a (!b) c) 3 1 ^^ run (rewriteCells x (!a) (!b) c) 3 1)=true := by
  rw [writes,writes,writes,writes,action,action]
  exact (show ∀ u v b r : Bool,(u ^^ (u ^^ (b ^^ r)) ^^ v ^^ (v ^^ (!b ^^ r)))=true
    by decide) _ _ _ _

end Rule30.Grid.Product
