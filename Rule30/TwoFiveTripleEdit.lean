import Rule30.TwoFiveTripleTransfer

/-!
A causal test at an arbitrary write of the input two. The command
seam is unchanged by a single-site intervention at any of the three
successive writes. The edited packet is certified for all continuations.
-/
namespace Rule30.Two.Feedback.Five.Triple.Edit
open Recurrent Control Rule30.Packet Routing.Op
open Rule30.Plan.Packed (join pack pack_bit pack_lt)
set_option Elab.async false

def bit (p : Stage) := decide (p=1)
def entryState (p : Stage) : State := [3,4,0][p.val]!
def age (i : Stage) := 2+i.val
def pos (i : Stage) : Int := 1+↑i.val
def hole (x : Row) (i : Stage) := run (frame x 1) (age i)
def flip (x : Row) (i : Stage) := toggle (hole x i) (pos i)
def exit (x : Row) (i : Stage) : Row := fun j => run (flip x i) (13-age i) (j-6)
def resume (x : Row) (p i : Stage) := frame (exit x i) (cost p-2)
def out (p i : Stage) : State :=
  if p=2 ∧ i≠1 then 3 else 1

def width (p : Stage) := if p=1 then 11 else 8
def core (p : Stage) := word p (bit p) (entryState p)

private theorem prep (p : Stage) :
    let s := entryState p
    let z := Stride.parse (path p s)
    Stride.elapsed z=13 ∧ Stride.checkSteps (prepared p s) (width p) 27
      (join 1 19 (prefixCode p) (packet s)) z=true := by decide +revert +kernel

variable {x y : Row} {p i : Stage}

theorem loaded (h : (gate p (bit p)).Live x y (entryState p)) :
    Has (frame x 1) (-19) (19+width p) (core p) ∧
    LeftEq (frame (frame x 1) 1) (Triple.tail p y) := by
  obtain ⟨l,g⟩ := entry h
  obtain ⟨e,k⟩ := prep p
  have z := Stride.sound l k
  rw [e] at z
  have l : Has (frame x 1) 0 (width p) (prepared p (entryState p)) := by
    intro j hi
    rw [z _ hi,frame]
    congr 1
    omega
  exact ready l (literal_safe p (bit p)) g

private def edge (p : Stage) (r : Fin 16) := join 1 4 r.val (core p)

set_option maxHeartbeats 2000000 in
private theorem guard (p i : Stage) (r : Fin 16) :
    let z := evolve (edge p r) (age i)
    agree 4 (evolve (z ^^^ (1 <<< 22)) (13-age i))
      (evolve z (13-age i))=true := by decide +revert +kernel

private theorem west (x : Row) (a : Int) (t : Nat) (i : Int) (hi : i+t<a) :
    run (toggle x a) t i=run x t i := by
  induction t generalizing i with
  | zero => rw [run,run,toggle,if_neg (by omega)]
  | succ t ih =>
    rw [run,run,Rule30.step,Rule30.step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

theorem shared (h : (gate p (bit p)).Live x y (entryState p)) :
    LeftEq (exit x i) (Triple.tail p y) := by
  obtain ⟨e,g⟩ := loaded h
  apply LeftEq.trans _ g
  intro j hi
  have t : age i≤4 := by unfold age;omega
  rw [exit,frame,show 13*1=age i+(13-age i) by omega,Rule30.run_add,
    show j-6*↑(1:Nat)=j-6 by omega]
  by_cases lo : j< -4
  · exact west _ _ _ _ (by unfold pos age;omega)
  let r : Fin 16 := ⟨pack (fun k => frame x 1 (-23+k)) 4,pack_lt _ _⟩
  have a : Has (frame x 1) (-23) 4 r.val := fun k h => by simp [r,pack_bit,h]
  have room : 8≤width p := by unfold width;split <;> decide
  have z : Has (hole x i) (-23+↑(age i)) (4+19+width p-2*age i) (evolve (edge p r) (age i)) :=
    (a.append e).after (age i) (by omega)
  have v := changed z 22
  rw [show (-23:Int)+↑(age i)+↑(22:Nat)=pos i by unfold age pos;omega] at v
  have d := (v.after (m:=4) (13-age i) (by omega)).replace (Nat.le_refl 4) (guard p i r)
  have b := z.after (m:=4) (13-age i) (by omega)
  let k := (j+4).toNat
  have E := (d k (by unfold k;omega)).symm.trans (b k (by unfold k;omega))
  rw [show (-23:Int)+↑(age i)+↑(13-age i:Nat)+↑k=j-6 by unfold k;omega] at E
  exact E

private def patch (p i : Stage) (k : Fin 2) :=
  evolve (join 1 (19+width p) (core p) k.val) (age i) ^^^ (1 <<< 18)
private def returned (p i : Stage) : State :=
  [1,3,3,1,2,1,3,1,3][3*p.val+i.val]!
private def cert (p i : Stage) (k : Fin 2) : Nat × String × Dense.Steps :=
  [(9,"13133",[(9,"13333"),(10,"13333"),(10,"33313")]),
   (9,"13133",[(9,"13333"),(10,"13333"),(10,"33313")]),
   (6,"1333",[(6,"31333"),(9,"31333"),(8,"13333")]),
   (6,"1333",[(6,"31333"),(9,"31333"),(8,"13333")]),
   (7,"333",[(6,"13333"),(9,"31333"),(8,"13333")]),
   (7,"333",[(6,"13333"),(9,"31333"),(8,"13333")]),
   (12,"11333",[(14,"33331")]),
   (12,"11333",[(14,"33331")]),
   (10,"1333",[(10,"1131313")]),
   (11,"3313",[(13,"13333")]),
   (12,"333",[(14,"33331")]),
   (12,"333",[(14,"33331")]),
   (8,"11333",[(9,"13333"),(10,"13333"),(10,"33313"),(12,"13333"),(12,"33133")]),
   (8,"11333",[(9,"13333"),(10,"13333"),(10,"33313"),(12,"13333"),(12,"33133")]),
   (8,"3313",[(10,"31333"),(8,"13333"),(8,"13333"),(10,"31333"),(10,"33313")]),
   (8,"3313",[(10,"31333"),(8,"13333"),(8,"13333"),(10,"31333"),(10,"33313")]),
   (8,"333",[(9,"13333"),(10,"13333"),(10,"33313"),(12,"13333"),(12,"33133")]),
   (8,"333",[(9,"13333"),(10,"13333"),(10,"33313"),(12,"13333"),(12,"33133")])][6*p.val+2*i.val+k.val]!

set_option maxHeartbeats 4000000 in
private theorem checked (p i : Stage) (k : Fin 2) :
    let r := cert p i k
    let u := patch p i k
    let t := 13-age i
    Stride.elapsed (Stride.parse r.2.1)=t ∧
    Stride.checkSteps (evolve u t) r.1 (19+width p+1-2*age i) u
      (Stride.parse r.2.1)=true ∧
    Five.check (returned p i) (clocks p) r.2.2 r.1 (evolve u t)=true :=
  by decide +revert +kernel

private theorem correct (p i : Stage) :
    (finish p).action (returned p i)=out p i := by
  rw [finish]
  split
  · subst p
    change returned 2 i=out 2 i
    decide +revert +kernel
  rw [Device.apply_map]
  decide +revert +kernel

theorem gate_flip (h : (gate p (bit p)).Live x y (entryState p)) (i : Stage) :
    Held (resume x p i) y (out p i) := by
  let j : Int := -19+↑(19+width p:Nat)
  let k : Fin 2 := ⟨pack (fun a => frame x 1 (j+a)) 1,pack_lt _ _⟩
  have a : Has (frame x 1) j 1 k.val := fun l b => by simp [k,pack_bit,b]
  have r : 8≤width p := by unfold width;split <;> decide
  have b : age i≤4 := by unfold age;omega
  have z := ((loaded h).1.append a).after (m:=19+width p+1-2*age i) (age i) (by omega)
  have v := changed z 18
  rw [show (-19:Int)+↑(age i)+↑(18:Nat)=pos i by unfold age pos;omega] at v
  have e : Has (flip x i) (-19+↑(age i)) (19+width p+1-2*age i) (patch p i k) := v
  obtain ⟨l,s,g⟩ := checked p i k
  have w := Stride.sound e s
  rw [l] at w
  have c : Has (exit x i) 0 (cert p i k).1 (evolve (patch p i k) (13-age i)) := by
    intro m hm
    rw [w m hm,exit]
    congr 1;omega
  have x1 := Five.run_all (qs:=clocks p) (ps:=(cert p i k).2.2) (s:=returned p i)
    (clocks_safe p) (y:=Dense.load (finish p).tape y) (shared h) c g
  have x2 := (finish p).run x1
  have len : (clocks p).length+(finish p).tape.length=cost p-2 := by
    have eq := duration p true
    rw [gate,Device.cost_seq,show (raw p true).cost=(clocks p).length+2 by rfl] at eq
    unfold Device.cost at eq
    omega
  rw [←frame_add,len,correct] at x2
  exact x2

end Rule30.Two.Feedback.Five.Triple.Edit
