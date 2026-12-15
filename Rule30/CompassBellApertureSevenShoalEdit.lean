import Rule30.CompassBellApertureSevenShoalRestart

namespace Rule30.Watched.Control.Seven.Edge.Shoal
open Well (Time Token cells copyTo)
open Tag (Bits)

variable {t : Time} {s : Row} {d m k : Nat}

def change (v w : Bits) :=
  ∃ a b : Bits, v=a++table.token (copyTo 28 0)++b ∧ w=a++table.token (copyTo 28 1)++b

private theorem encodeAround (a : Token) (h u v w : List Token) :
    table.encode (h++(u++[a]++v)++w)=
      table.encode (h++u)++table.token a++table.encode (v++w) := by
  simp only [Tag.Table.encode,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
    List.append_assoc,List.nil_append]

theorem Window.replace {s' : Row} {i : Int} (u : Window control t s d m) (l : 2<i)
    (j : i+↑d+2<↑m) (a : s i=false) (b : s' i=true) (g : ∀ y,y≠i → s y=s' y) (k : Nat) :
    Window control t s' d m ∧ change (raw t s d m k) (raw t s' d m k) := by
  refine ⟨⟨u.short,fun y e => (g _ (by omega)).symm.trans (u.west y e),
    fun y e => (g _ (by omega)).symm.trans (u.east y e)⟩,?_⟩
  let n := (i+↑d).toNat
  have h : (n:Int)=i+↑d := by unfold n;omega
  let body (z : Row) (o : Nat) := copyTo (labels t o) (line control z d o)
  have d0 (z : Row) : body z n=copyTo 28 (Scan.binary (z i) false) := by
    simp only [body,labels,line,if_neg (by omega : ¬n<2),decide_eq_false (by omega : ¬n≤d+2),
      show (n:Int)-↑d=i by omega]
    cases z i <;> rfl
  have f (q : Nat) (p : q≠n) : body s q=body s' q := by
    simp only [body,line,g _ (by omega : (q:Int)-↑d≠i)]
  have r (z : Row) : cells m (body z)=
      cells n (body z)++[body z n]++cells (m-(n+1)) (fun o => body z (n+1+o)) := by
    conv => lhs;rw [show m=n+1+(m-(n+1)) by omega,Well.splitCells,Well.longer]
  have e : cells n (body s)=cells n (body s') := Well.cellsEq (fun q v => f _ (by omega))
  have z : cells (m-(n+1)) (fun o => body s (n+1+o))=
      cells (m-(n+1)) (fun o => body s' (n+1+o)) := Well.cellsEq (fun _ _ => f _ (by omega))
  let header := cells (Scan.period k) (fun i => Token.kc (Scan.stage 0 i))++[Token.sc]
  let tail := cells (m-(n+1)) (fun o => body s' (n+1+o))++[Token.ec 28]
  refine ⟨table.encode (header++cells n (body s')),table.encode tail,?_⟩
  change table.encode (header++cells m (body s)++[Token.ec 28])=_ ∧
    table.encode (header++cells m (body s')++[Token.ec 28])=_
  rw [r,r,e,z,d0,d0,a,b,show Scan.binary false false=0 by rfl,show Scan.binary true false=1 by rfl]
  exact ⟨encodeAround _ _ _ _ _,encodeAround _ _ _ _ _⟩

end Rule30.Watched.Control.Seven.Edge.Shoal
