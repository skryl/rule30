import Rule30.BobbinLogicReturnCallsAgesPush

/-! A nonempty rule forces a restriction at every phase of an active
table. This also applies to the echo loop without any phase hypothesis. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Ages.Edge
open HiddenTile.Ivy.Fifo (Word cursor)
open Tail
open Drift (Sends)
set_option Elab.async false
set_option maxRecDepth 12000

def Clean (w : Tape) := ¬Ends w [2] ∧ ¬Ends w [4]

theorem echoes {c : Block} {u : Program} (h : Echoes c u) :
    Clean c.test.middle ∧ Clean c.data.middle := by
  have ban (k : Nat) (l : 0<k) (a : Ends c.test.middle (Reel.ticks 2 k)) : False := by
    have ever (r : Nat) : ∃n,r<n ∧ Ends c.test.middle (Reel.ticks 2 n) := by
      induction r with
      | zero => exact ⟨k,l,a⟩
      | succ r ih =>
        obtain ⟨n,t,w⟩ := ih
        obtain ⟨m,_,y,f⟩ := dataTwo h true (by omega) (guardTwo h w)
        exact ⟨m,by have k := y (List.cons_ne_nil _ _);omega,f⟩
    obtain ⟨m,t,b⟩ := ever c.test.middle.length
    have v := b.size
    rw [Reel.ticks_size] at v
    omega
  have two (p : Ends c.data.middle [2]) : False := by
    obtain ⟨m,x,_,r⟩ := dataTwo h true (n:=1) (by decide) p
    exact ban m x r
  have four (p : Ends c.data.middle [4]) : False :=
    List.cons_ne_nil _ _ (dataFour h p).1
  exact ⟨⟨fun r => ban 1 (by decide) r,fun r => four (guardFour h r)⟩,two,four⟩

variable {p : CTS.Program} {i j : Fin p.size} {d : Tail.Plan p}

theorem orbit {P : Fin p.size → Prop} (s : ∀i,P i → P (Tail.advance p i)) (h : P i) : P j := by
  have walk (n : Nat) : P (cursor p (i.val+n)) := by
    induction n with
    | zero =>
      have g : cursor p (i.val+0)=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
      rw [g];exact h
    | succ n ih =>
      rw [←Nat.add_assoc,←Tail.next]
      exact s _ ih
  have y := walk (p.size+j.val-i.val)
  have e : cursor p (i.val+(p.size+j.val-i.val))=j := by
    rw [show i.val+(p.size+j.val-i.val)=p.size+j.val by omega]
    exact Fin.ext (by simp only [cursor,Nat.add_mod_left,Nat.mod_eq_of_lt j.isLt])
  rw [e] at y
  exact y

def HasRun (d : Tail.Plan p) (k : Nat) (i : Fin p.size) :=
  ∃e m,k<m ∧ Ends (d.active i e).test.middle (Reel.ticks 2 m)

def HasFour (d : Tail.Plan p) (i : Fin p.size) :=
  ∃e,Ends (d.active i e).test.middle [4]

theorem moves (h : Closed d) {k : Nat} (a : HasRun d k i) :
    ∃e m, k<m ∧ (p.rules i≠[] → k+1<m) ∧
      Ends (d.active (Tail.advance p i) e).test.middle (Reel.ticks 2 m) := by
  obtain ⟨e,n,t,r⟩ := a
  have g := (h i).2 e
  obtain ⟨m,x,y,w⟩ := dataTwo g true (by omega) (guardTwo g r)
  exact ⟨_,m,by omega,fun u => by have := y u; omega,w⟩

theorem passes (h : Closed d) {k : Nat} (a : HasRun d k i) : HasRun d k j := by
  refine orbit (P:=HasRun d k) ?_ a
  intro v u
  obtain ⟨e,m,l,_,b⟩ := moves h u
  exact ⟨e,m,l,b⟩

theorem grows (h : Closed d) (ne : p.rules j≠[]) (a : HasRun d 0 i) (k : Nat) :
    HasRun d k j := by
  induction k with
  | zero => exact passes h a
  | succ k ih =>
    obtain ⟨e,m,_,t,b⟩ := moves h ih
    exact passes (i:=Tail.advance p j) h ⟨e,m,t ne,b⟩

theorem active (h : Closed d) (ne : p.rules j≠[]) (i : Fin p.size) (e : Bool) :
    Clean (d.active i e).test.middle ∧ Clean (d.active i e).data.middle := by
  have noRun (v : Fin p.size) (u : HasRun d 0 v) : False := by
    obtain ⟨b,m,l,a⟩ := grows h ne u
      ((d.active j false).test.middle.length+(d.active j true).test.middle.length)
    have r := a.size
    rw [Reel.ticks_size] at r
    cases b <;> omega
  have noFour (v : Fin p.size) (u : HasFour d v) : False := by
    have a : HasFour d j := by
      refine orbit (P:=HasFour d) ?_ u
      rintro k ⟨r,t⟩
      have g := (h k).2 r
      exact ⟨_,(dataFour g (guardFour g t)).2⟩
    obtain ⟨r,t⟩ := a
    have g := (h j).2 r
    exact ne (dataFour g (guardFour g t)).1
  have g := (h i).2 e
  refine ⟨⟨fun a => noRun i ⟨e,1,by decide,a⟩,fun a => noFour i ⟨e,a⟩⟩,?_,?_⟩
  · intro z
    obtain ⟨m,x,_,r⟩ := dataTwo g true (n:=1) (by decide) z
    exact noRun (Tail.advance p i) ⟨_,m,x,r⟩
  intro z
  exact noFour (Tail.advance p i) ⟨_,(dataFour g z).2⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Ages.Edge
