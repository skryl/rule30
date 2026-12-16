import Rule30.PentaPostRelay

/-! Insert only the payload into any background. A break of the
station's exact period can already be forced on an immortal input
at the first possible contact. -/
namespace Rule30.Penta.Post.Entrance
set_option Elab.async false
open Literal (Bell repeatOne)

def insert (bg : Row) (i : Int) (D n : Nat) (u : Signal) : Row :=
  fun z => if i-↑(D+n)<z ∧ z≤i-↑D then u (i-↑D-z).toNat else bg z

theorem accessible (bg : Row) (i : Int) (D n : Nat) : Open (insert bg i D n) i D n := by
  constructor
  · intro u v z e
    rw [insert,insert,if_neg (by omega),if_neg (by omega)]
  intro u v j h _
  rw [insert,insert,if_pos (by omega),if_pos (by omega),show (i-↑D-(i-↑(D+j))).toNat=j by omega]

variable {rows : Signal → Row} {i : Int} {D n p m : Nat}

theorem break_first (h : Open rows i D n) (l : 2≤n) (a : 0<p) (u : p≤D) :
    ∃v, (¬Halts CTS.next CTS.halted (CTS.initial repeatOne (word n v))) ∧
      run (rows v) D i ≠ run (rows v) (D-p) i := by
  let x : Signal := fun j => decide (j=1)
  let y : Signal := fun _ => true
  have hx := Literal.never (high (u:=x) (j:=1) (n:=n) (by omega) rfl)
  have hy := Literal.never (high (u:=y) (j:=1) (n:=n) (by omega) rfl)
  have z : run (rows x) D i ≠ run (rows y) D i :=
    changes h x y (d:=0) (by omega) (fun _ e => by omega) (by decide)
  have w : run (rows x) (D-p) i=run (rows y) (D-p) i :=
    same h _ _ (by omega) (fun _ e => by omega)
  by_cases g : run (rows x) D i=run (rows x) (D-p) i
  · exact ⟨y,hy,fun e => z (g.trans (w.trans e.symm))⟩
  exact ⟨x,hx,g⟩

theorem all_backgrounds (bg : Row) (i : Int) (D n : Nat) (b : Bell m)
    (l : m<n) (A : Nat) (a : A≤D) :
    ¬∀u,b.Fired (watch i (insert bg i D n u) A) ↔
      Halts CTS.next CTS.halted (CTS.initial repeatOne (word n u)) :=
  decision (accessible bg i D n) b l A a

end Rule30.Penta.Post.Entrance
