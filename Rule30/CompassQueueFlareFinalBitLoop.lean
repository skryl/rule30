import Rule30.CompassQueueFlareFinalBitClock

/-!
Literal samples of all six queues on the continuing branch.
These readings alone can be explained by the periodic background.
The causal experiment on the newly emitted pair is separate.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.FinalBit
set_option Elab.async false

def read (x : Row) (n : Nat) : Word := List.ofFn fun j : Fin n => x (10+↑j.val)
def visible (x : Row) (v : Word) := read x v.length=v
def wall (t : Nat) : Row := fun j => bit (38+j+39*↑t)

variable {d k j : Nat} {a : Int}

private theorem clear (m : Nat) :
    let v := List.ofFn fun j : Fin m => if j.val=0 then true else true
    Bell.Crest.Scan.Relay.Clear (Cut.Double.middle v++[true]) := by
  dsimp only
  intro j h
  have e := List.mem_of_getElem? h
  simp [Cut.Double.middle] at e

theorem background (d t : Nat) (h : a<123) :
    run (board d true) t a=wall t a := by
  let v := List.ofFn fun j : Fin (slots d) => if j.val=0 then true else true
  obtain ⟨z,r⟩ := Bell.Crest.Scan.Relay.remains (Cut.Double.middle v) true (clear _)
  rw [row,Cut.Double.identity,panel,Cut.Double.stretched,Bell.Crest.Scan.Relay.encoded]
  rw [(z.protected r t).1 _ (by unfold gate;omega),wall]
  exact same (by unfold gate;omega)

theorem periodic {u v : Nat} (h : u%11=v%11) : wall u=wall v := by
  funext i
  exact same (by omega)

theorem baseline (d k j : Nat) (l : j<6) (e : a<123) :
    run (board d true) (stamp (6*k+j)) a=wall (delay j) a := by
  rw [background _ _ e,schedule _ _ l,periodic (u:=572*k+delay j) (v:=delay j) (by omega)]

private theorem cycleWords : ∀ j : Fin 6, (state [true] j.val).tape.length≤3 ∧
    visible (wall (delay j.val)) (state [true] j.val).tape := by unfold visible;decide +kernel

theorem late (h : rounds d≤k) (l : j<6) :
    let w := input d true
    let n := 6*k+j
    let q := (state w n).tape
    q.length≤3 ∧ q=(writes w n).drop (n-w.length) ∧
    visible (run (board d true) (stamp n)) q := by
  dsimp only
  have e := accounting (input d true) (6*k+j)
  have s : (input d true).length≤6*k+j := by rw [length];have := growth d;omega
  rw [List.drop_append_eq_append_drop,List.drop_eq_nil_of_le s,List.nil_append] at e
  refine ⟨?_,e,?_⟩
  · rw [advance (live h)]
    exact (cycleWords ⟨j,l⟩).1
  rw [advance (live h)]
  obtain ⟨f,g⟩ := cycleWords ⟨j,l⟩
  dsimp only at f g
  unfold visible read at *
  rw [←g] -- the right hand side and the word length
  rw [List.length_ofFn]
  congr 1
  funext i
  exact baseline _ _ _ l (by omega)

theorem everyCommand (h : 6*rounds d≤j) :
    let w := input d true
    let q := (state w j).tape
    q.length≤3 ∧ q=(writes w j).drop (j-w.length) ∧
    visible (run (board d true) (stamp j)) q := by
  rw [←Nat.div_add_mod j 6]
  exact late (by omega) (by omega)

theorem output (h : rounds d≤k) :
    let w := input d true
    let n := 6*k+3
    (state w n).tape=[true,true] ∧
    writes w (n+1)=writes w n++[false,true] ∧
    (state w (n+1)).tape=[true,false,true] ∧
    read (run (board d true) (stamp n)) 2=[true,true] ∧
    read (run (board d true) (stamp (n+1))) 3=[true,false,true] := by
  have a := (late h (j:=3) (by decide)).2.2
  have b := (late h (j:=4) (by decide)).2.2
  dsimp only at a b ⊢
  rw [advance (live h)] at a b
  rw [advance (live h),writes,emission,advance (live h),
    show 6*k+3+1=6*k+4 by omega,advance (live h)]
  exact ⟨rfl,rfl,rfl,a,b⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.FinalBit
