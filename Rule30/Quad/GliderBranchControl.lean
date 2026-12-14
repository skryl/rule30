import Rule30.Quad.GliderBranchRead

/-! A comparison writes a literal selector. The addressed memory
bit starts the next arithmetic operation. Diagnostic interventions
can change the selector or replace only the two memory bits. -/
namespace Rule30.Quad.Glider.Branch
open Ruler Packet
open Courier (Below)

variable {x : Row} {j : Int} {q a b : Bool} {w : Block} {gs : Program}

def next (j : Int) (w : Block) := j-↑(6766+5048*w.length:Nat)
def duration (w : Block) := 5156+3864*w.length

theorem Machine.test (h : Machine x j q (.compare w::gs)) (v : 0≤score w q) :
    Machine (frame x (duration w)) (next j w) (score w q==0) gs := h.step v

theorem Machine.zero (h : Machine x j q (.compare w::gs)) (v : 0≤score w q) :
    let k := cut j w-3
    let z := frame x (baseTime w.length+2)
    z k=(score w q==0) ∧ z (k+1)=true ∧
    ∀ b,Machine (frame (Courier.set z k b) 2472) (next j w) b gs := by
  have g : Below x (stop j w (load (next j w) gs)) (cut j w) := by
    intro i hi
    rw [h.base i (by unfold cut edge at hi;omega),arithmetic,Courier.paste,if_pos hi]
    rfl
  have e := signal h.base h.port v
  have r := e.guard g
  obtain ⟨u,f⟩ := guardPair r e.test
  dsimp only
  rw [add]
  refine ⟨u,f,?_⟩
  intro b
  have p := guardLow r
  have d := accept (j:=cut j w-3) (y:=load (next j w) gs)
    (x:=Courier.set (frame (frame x (baseTime w.length)) 2) (cut j w-3) b) (q:=b)
    (by intro i hi;rw [Courier.set,if_neg (by omega)];exact p i hi)
    (by rw [Courier.set,if_pos rfl]) (by rw [Courier.set,if_neg (by omega)];exact f)
  rw [show cut j w-3-3245=next j w by unfold cut edge next;omega] at d
  exact ⟨d.1,d.2⟩

theorem Machine.stored (h : Machine x j q (.lookup a b::gs)) :
    Table.Stored x (j-2753) a b :=
  Table.loaded (y:=Table.place (j-5506) Table.track (load (j-5506) gs))
    (by rw [Int.sub_add_cancel];exact h.lower)

theorem Machine.reload (h : Machine x j q (.lookup a b::gs)) (c d : Bool) :
    Machine (Table.put x (j-2753) c d) j q (.lookup c d::gs) := by
  constructor
  · intro i hi
    rw [(Table.putBits ..).2.2 _ (by omega) (by omega)]
    exact h.port i hi
  let k := j-2753
  let y := Table.place (j-5506) Table.track (load (j-5506) gs)
  have t : Table.Stored (load j (.lookup c d::gs)) k c d := (Table.installed k (Table.table c d) y).1
  intro i hi
  by_cases small : i<k
  · rw [(Table.putBits ..).2.2 _ (by unfold k at small;omega) (by unfold k at small;omega)]
    exact (h.lower _ hi).trans (Table.placement k y a b c d i small)
  have fit : (i-k).toNat<2753 := by unfold k at *;omega
  have eq := ((h.stored.load c d) _ fit).symm.trans (t _ fit)
  unfold k at eq
  rw [show j-2753+↑(i-(j-2753)).toNat=i by omega] at eq
  exact eq

theorem Machine.handoff (h : Machine x j q (.lookup a b::gs)) :
    Table.Port (frame x 2114) (j-2753) (Table.pick a b q) ∧
    Below (frame x 2114) (Table.place (j-5506) Table.track (load (j-5506) gs)) (j-2753) :=
  Branch.lookup h.lower h.port

theorem Machine.selected (h : Machine x j q (.lookup a b::gs)) :
    x (j+5)=q ∧ x (j-65)=a ∧ x (j-18)=b ∧ x (j-2748)=true ∧
      frame x 2114 (j-2748)=Table.pick a b q := by
  obtain ⟨l,r,m⟩ := h.stored.bits
  have f := h.handoff.1.bit
  rw [show j-2753+2688=j-65 by omega] at l
  rw [show j-2753+2735=j-18 by omega] at r
  rw [show j-2753+5=j-2748 by omega] at f m
  exact ⟨h.port.bit,l,r,m,f⟩

theorem Machine.replace (h : Machine x j q (.lookup a b::gs)) (u : Bool) :
    Machine (frame (Courier.set (frame x 2114) (j-2748) u) 2114) (j-5506) u gs := by
  obtain ⟨a,b⟩ := h.handoff
  have c := a.replace u
  rw [show j-2753+5=j-2748 by omega,show j-2753=j-5506+2753 by omega] at c
  obtain ⟨g,v⟩ := Table.transmit (y:=load (j-5506) gs) (by
    intro i hi
    rw [Courier.set,if_neg (by omega)]
    exact b _ (by omega)) c
  exact ⟨g,v⟩

theorem Machine.feedback {u : Block}
    (h : Machine x j q (.compare w::.lookup a b::.compare u::gs)) (v : 0≤score w q) :
    let k := next j w
    let z := frame x (duration w)
    let bit := Table.pick a b (score w q==0)
    let y := frame z (4228+headTime bit)
    z (k-65)=a ∧ z (k-18)=b ∧ frame z 2114 (k-2748)=bit ∧
    y (k-6557)=bit ∧ Tally.Mark (frame z (4228+lead bit)) (k-9024) false := by
  have d := h.test v
  have f : Machine (frame (frame x (duration w)) 4228) (next j w-5506)
      (Table.pick a b (score w q==0)) (.compare u::gs) := d.step trivial
  have g := f.activate
  dsimp only
  rw [add (frame x _),add (frame x _) 4228,
    show next j w-6557=next j w-5506-1051 by omega,
    show next j w-9024=next j w-5506-3518 by omega]
  exact ⟨d.selected.2.1,d.selected.2.2.1,d.selected.2.2.2.2,g.2.1,g.2.2.2⟩

end Rule30.Quad.Glider.Branch
