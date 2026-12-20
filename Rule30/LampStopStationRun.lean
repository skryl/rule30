import Rule30.LampStopStation

/-!
The inputs need no intervention. Once the first three trials have
missed, every further eligible trial has a legal physical input
triple. It launches the alarm exactly when A and C are both high.
-/
namespace Rule30.LampStop.Station
open Quick Quick.Stop Quick.Stop.Free Quick.Stop.Free.Port
open Packet Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 9000

def eligible (x : Row) (k : Nat) := ∀ j<k, issued x j=false

def A (x : Row) (k : Nat) := run x (11*k+2) 21
def B (x : Row) (k : Nat) := run x (11*k+2) 22
def C (x : Row) (k : Nat) := run x (11*k+2) 23
def G (x : Row) (k : Nat) := run x (11*k+3) 22

variable {x y : Row} {k : Nat}

private def bits (p : Nat) := evolve (join 1 32 0xa5a8e9cd p) 2
private def legal (p : Nat) := Map.Wave.cold p=true ∨ p=39 ∨ p=125

private theorem table : ∀ i : Fin 128,
    Map.Wave.cold i.val=true ∨ i.val=39 ∨ i.val=125 →
    let q := bits i.val
    rails (q.testBit 30) (q.testBit 31) (q.testBit 32)=true ∧
    decide (choose i.val≠0)=(q.testBit 30 && q.testBit 32) := by decide +kernel

private theorem values (h : Primed x) (e : eligible x k) (l : 3≤k) :
    legal (operand (run x (11*k))) := by
  rcases Map.Wave.classify h e l with q|q
  · exact Or.inl q.1
  exact Or.inr q.1

private theorem triple (h : Primed x) (v : legal (operand x)) :
    Inputs x (run x 2) ∧ decide (delay x≠0)=(run x 2 21 && run x 2 23) := by
  have o : Has x (-11+↑(32:Nat)) 7 (operand x) :=
    fun _ hi => Port.bit x hi
  have q : Has (run x 2) (-9) 35 (bits (operand x)) :=
    ((start h).append o).after 2 (by decide)
  have b := table ⟨operand x,Nat.mod_lt _ (by decide)⟩ v
  dsimp only at b
  rw [q 30 (by decide),q 31 (by decide),q 32 (by decide)] at b
  exact ⟨⟨fun _ _ => rfl,b.1⟩,b.2⟩

theorem ordinary (h : Primed x) (e : eligible x k) (l : 3≤k) :
    Output (run x (11*k)) (run x (11*k+3)) ∧
    rails (A x k) (B x k) (C x k)=true ∧
    issued x k=(A x k && C x k) ∧ G x k=nand (A x k) (C x k) := by
  have r := h.visit e
  obtain ⟨u,a⟩ := triple r (values h e l)
  have g := gate r u
  simp only [A,B,C,G,run_add x (11*k)]
  exact ⟨g.1,u.data,a,g.2⟩

theorem decision (h : Primed x) (e : eligible x k) (l : 3≤k) :
    G x k=(!issued x k) := by
  have g := ordinary h e l
  rw [g.2.2.2,g.2.2.1,nand]

private theorem pulse (o : Output x y) (g : y 22=true) :
    y 21=false ∧ run y 2 21=true ∧ run y 3 22=false := by
  have edge : Has y (-8+↑(30:Nat)) 1 1 := by
    intro i hi
    rw [show i=0 by omega]
    exact g.symm
  have a := o.frame.append edge
  have b := Quick.Seven.Library.Steer.Cone.sound (t:=2) (m:=28) a (by decide +kernel)
  have c := Quick.Seven.Library.Steer.Cone.sound (t:=3) (m:=28) a (by decide +kernel)
  exact ⟨(a 29 (by decide)).symm,(b 27 (by decide)).symm,(c 27 (by decide)).symm⟩

private def data (p : Nat) := join 1 32 0xa5a8e9cd p
private theorem right : ∀ i : Fin 128, Map.Wave.cold i.val=true →
    if i.val.testBit 2 then (evolve (data i.val) 1).testBit 33=false
    else Quick.Seven.Library.Steer.Cone.anyOf 39 (data i.val) 7 28 [0xae21995,0xee21995]=true := by decide +kernel

private theorem switched (h : Primed x) (v : Map.Wave.cold (operand x)=true) :
    (x 23=true ∧ run x 1 23=false) ∨ (x 23=false ∧ run x 7 23=true) := by
  have a : Has x (-11) 39 (data (operand x)) :=
    (start h).append (m:=7) (fun _ hi => Port.bit x hi)
  have t := right ⟨operand x,Nat.mod_lt _ (by decide)⟩ v
  dsimp only at t
  cases eq : (operand x).testBit 2 with
  | true =>
    rw [if_pos eq] at t
    exact Or.inl ⟨(Port.bit x (i:=2) (by decide)).symm.trans eq,
      ((a.after (m:=37) 1 (by decide)) 33 (by decide)).symm.trans t⟩
  | false =>
    rw [if_neg (by rw [eq];decide)] at t
    obtain ⟨q,m,u⟩ := Quick.Seven.Library.Steer.Cone.choices a t
    refine Or.inr ⟨(Port.bit x (i:=2) (by decide)).symm.trans eq,
      (u 27 (by decide)).symm.trans ?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl <;> decide

/-- Every one of the three sites takes both values *within* each
ordinary miss. The following gate reads freshly changed cells. -/
theorem rewritten (h : Primed x) (e : eligible x (k+1)) (l : 3≤k) :
    let t := 11*k
    run x (t+3) 21=false ∧ run x (t+5) 21=true ∧
    run x (t+3) 22=true ∧ run x (t+6) 22=false ∧
    ((run x t 23=true ∧ run x (t+1) 23=false) ∨
      (run x t 23=false ∧ run x (t+7) 23=true)) := by
  have prev : eligible x k := fun i hi => e i (by omega)
  have miss := e k (by omega)
  have a : G x k=true := by rw [decision h prev l,miss];rfl
  have v : Map.Wave.cold (operand (run x (11*k)))=true := by
    rcases Map.Wave.classify h prev l with r|r
    · exact r.1
    rw [issued,r.2.1] at miss
    contradiction
  obtain ⟨p,q,r⟩ := pulse (ordinary h prev l).1 a
  have s := switched (h.visit prev) v
  rw [←run_add,←run_add] at s
  rw [←run_add,show 11*k+3+2=11*k+5 by omega] at q
  rw [←run_add,show 11*k+3+3=11*k+6 by omega] at r
  exact ⟨p,q,a,r,s⟩

end Rule30.LampStop.Station
