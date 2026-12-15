import Rule30.CompassBellCrestPivotPortEntries

namespace Rule30.HiddenTile.Difference.Pivot.Port
open Buffer (spanTime)

variable {x y : Row} {a b v w s : Bool} {n : Nat}

theorem State.high (p : State x a b n s []) (q : State y v w n s [])
    (h : ∀i≥port n,x i=y i) :
    ∀i≥-14,run x (69+spanTime n) i=run y (69+spanTime n) i := by
  rw [State,show origin n ([] : List Card).length=port n by simp [origin],chain] at p q
  have g : ∀i≥center n-69,x i=y i := by
    intro i hi
    by_cases e : port n≤i
    · exact h _ e
    rw [p.2 _ (by omega),q.2 _ (by omega),dock,dock,if_neg (by omega),if_neg (by omega)]
  have z : ∀i≥edge n,run x 69 i=run y 69 i := by
    intro i hi
    by_cases e : center n≤i
    · exact forward g _ _ (by omega)
    rw [(docked p.2).2 _ (by omega),(docked q.2).2 _ (by omega),
      terminal,terminal,if_neg (by omega),if_neg (by omega)]
  rw [run_add,run_add]
  intro i hi
  exact forward z _ _ (by unfold edge;omega)

theorem finalHigh (a b v w s : Bool) (cs : List Card) :
    ∀i≥-14,run (load a b s cs) (date cs.length) i=run (load v w s cs) (date cs.length) i := by
  have p := initial a b s cs
  have q := initial v w s cs
  have e := relative (cs:=[]) (ds:=[]) a b v w s cs rfl
  rw [List.append_nil,show origin (margin cs.length) ([] : List Card).length=port (margin cs.length)
    by simp [origin]] at e
  have h := State.high (across (rs:=[]) cs (by rw [List.append_nil];exact p :
      State (load a b s cs) a b (margin cs.length) s (cs++[])))
    (across (rs:=[]) cs (by rw [List.append_nil];exact q :
      State (load v w s cs) v w (margin cs.length) s (cs++[]))) e
  rw [←run_add,←run_add,←Nat.add_assoc] at h;exact h

theorem finalEntries (a b s : Bool) (cs : List Card) (l r : Bool) :
    run (load (a ^^ l) (b ^^ r) s cs) (date cs.length)=
      change (run (load a b s cs) (date cs.length)) l r false := by
  have g (u v : Bool) : Ready (run (load u v s cs) (date cs.length)) u v := by
    rw [date,contact,run_add]
    exact (initial _ _ _ _).finish.ready
  have p := g (a ^^ l) (b ^^ r)
  have q := changed (g a b) l r false
  funext i
  by_cases west : i≤ -32
  · rw [p.1 i west,q.1 i west]
  by_cases near : i< -14
  · have z := (p.2 (i+64).toNat (by omega)).trans (q.2 (i+64).toNat (by omega)).symm
    rwa [show (-64:Int)+↑(i+64).toNat=i by omega] at z
  rw [finalHigh _ _ a b _ _ i (by omega),change,if_neg (by omega),if_neg (by omega)]
  simp

end Rule30.HiddenTile.Difference.Pivot.Port
