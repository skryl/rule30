import Rule30.TrackSpoolSpindlePortalShadeLatchRotorMachine

/-!
One-cell causal test for the eight-state register. The edited orbit
is a separate diagnostic. At any table boundary, a single change to
the live frame switches q to q+4 modulo eight. Every later table
uses that switched state and the original prepared commands.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Shade.Latch.Rotor.Control
variable {x s : Tape} {n j t : Nat} {q : Index}

def offset (q : Index) : Nat := if q.val%2=0 then 1 else 0
def live (q : Index) := (word q).testBit (offset q)
def flip (q : Index) := q+4

theorem index_lt (q : Index) : offset q<9 := by unfold offset;split <;> decide

theorem edited (h : drop (steps x t) n=join q s) :
    drop (Rec.edited x (n+offset q) t (!live q)) n=join (flip q) s := by
  have p : ∀(q : Index) (i : Fin 9),
      (if i.val=offset q then !live q else (word q).testBit i.val)=
        (word (flip q)).testBit i.val := by decide +kernel
  rw [Rec.edited,run_eq]
  funext j
  have r := congrFun h j
  rw [drop] at r
  rw [drop,replace,r,join,join,Rec.concat,Rec.concat]
  by_cases y : j<9
  · rw [if_pos y,if_pos y]
    simp only [show n+j=n+offset q ↔ j=offset q by omega]
    exact p q ⟨j,y⟩
  have u := index_lt q
  rw [if_neg y,if_neg y,if_neg (by omega)]

def location (z : List Bool) (b : Bool) (fs : List Table) : Int :=
  ↑(time z.length fs.length)-↑(ray z.length fs.length+offset (point z b fs):Nat)

def trial (z : List Bool) (b : Bool) (fs us : List Table) :=
  Rec.trial (board z b (fs++us)) (time z.length fs.length) (location z b fs)
    (!live (point z b fs))

theorem support (z : List Bool) (b : Bool) (fs us : List Table) (j : Int) :
    trial z b fs us j≠Rule30.run (board z b (fs++us)) (time z.length fs.length) j ↔
      j=location z b fs := by
  rw [trial,Rec.trial]
  by_cases h : j=location z b fs
  · subst j
    rw [if_pos rfl]
    have e : Rule30.run (board z b (fs++us)) (time z.length fs.length)
        (location z b fs)=live (point z b fs) := actual z b fs us _ (index_lt _)
    rw [e]
    simp
  rw [if_neg h]
  simp [h]

theorem outcome (z : List Bool) (b : Bool) (fs gs us : List Table) (j : Nat) (l : j<9) :
    let t := time z.length (fs++gs).length
    let n := ray z.length (fs++gs).length
    Rule30.run (trial z b fs (gs++us)) (2976*gs.length) (↑t-↑(n+j:Nat))=
      (word (apply gs (flip (point z b fs)))).testBit j := by
  let m := ray z.length fs.length+offset (point z b fs)
  let a := !live (point z b fs)
  let w := 4392*(fs++(gs++us)).length
  let d := supply (fs++(gs++us))
  let c := Crop.crop z b d w
  have p : ray z.length (fs++gs).length+j<Crop.size z.length w := by
    unfold ray Crop.size w
    rw [List.length_append,List.length_append,List.length_append]
    omega
  have timeEq : time z.length (fs++gs).length-time z.length fs.length=2976*gs.length := by
    unfold time
    rw [List.length_append]
    omega
  have e := Rec.placed c m (time z.length fs.length) a (time z.length (fs++gs).length)
    (ray z.length (fs++gs).length+j) (by unfold time;rw [List.length_append];omega)
  rw [run_eq,timeEq] at e
  have h := edited (arrive z b fs (gs++us) (fun _=>false))
  rw [show script (gs++us)=script gs++script us by
    rw [script,List.flatMap_append];rfl,load_append] at h
  have v := execute (g:=script gs) (by unfold ray;omega) h
  rw [(geometry gs).1,(geometry gs).2,semantics,show ray z.length fs.length+
      4392*gs.length=ray z.length (fs++gs).length by unfold ray;rw [List.length_append];omega] at v
  dsimp only
  refine e.symm.trans ((through ?_ _ _ p).trans ((Stage.unpack v).1 j l))
  intro k u
  rw [Rec.edited,Rec.edited,replace,replace,run_eq,run_eq]
  exact congrArg (fun y=>if k=m then a else y) (through (Crop.same z b d w) _ k u)

end Shade.Latch.Rotor.Control
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
