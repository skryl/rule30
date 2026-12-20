import Rule30.BobbinLogicTailRenewShort

/-! The six-high lower bound still applies when the two arms can
enter entirely different controllers. Only two further active pops
are needed. Surrounding words and outgoing phases are free. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Renew
open Ages.Fold (image SendsTo)
set_option Elab.async false

def returns (c : Tape) (b : Bool) (r : Tape) :=
  ∃q e s t,SendsTo (Base25.Switch.output (some b) q) c e (s++r++t)

def ready (c : Tape) := ∃r,returns c true r ∧ 0<(image r).length

theorem pressure {c : Tape} (h : ready c) : 5≤(image c).length := by
  obtain ⟨r,⟨q,e,s,t,g⟩,a⟩ := h
  have p := bound (necessary g)
  apply Classical.byContradiction
  intro l
  rw [finish,erased (by omega),Action.below.append,quiet [] (.inl rfl)] at p
  exact Nat.not_lt_of_ge (show (image r).length≤0 from p) a

theorem two {c r v : Tape} (x : returns c false r) (y : returns c true v)
    (a : ready r) (b : ready v) : 6≤(image c).length := by
  have s := pressure a
  have t := pressure b
  have p := pressure (c:=c) ⟨v,y,by omega⟩
  apply Classical.byContradiction
  intro l
  obtain ⟨q,e,u,z,h⟩ := x
  obtain ⟨k,f,m,n,g⟩ := y
  obtain ⟨d,j⟩ := shrinks (w:=image c) (by omega) (by omega) (fun i => if i then k else q)
  cases d
  · have w := bound (necessary h)
    exact Nat.not_lt_of_ge (show (image c).length≤(finish false q (image c)).length by omega) j
  have w := bound (necessary g)
  exact Nat.not_lt_of_ge (show (image c).length≤(finish true k (image c)).length by omega) j

/-- The control family can be infinite. No exact self-copy is assumed. -/
theorem network (A : Tape → Prop)
    (active : ∀c,A c → 0<(image c).length)
    (closed : ∀c,A c → ∀b,∃r,A r ∧ returns c b r)
    {c : Tape} (z : A c) : 6≤(image c).length := by
  have h (w : Tape) (v : A w) : ready w := by
    obtain ⟨r,j,k⟩ := closed w v true
    exact ⟨r,k,active _ j⟩
  obtain ⟨r,p,x⟩ := closed c z false
  obtain ⟨v,q,y⟩ := closed c z true
  exact two x y (h _ p) (h _ q)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Renew
