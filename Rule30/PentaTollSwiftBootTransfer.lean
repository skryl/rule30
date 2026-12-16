import Rule30.PentaTollSwiftBootSend

/-! The finite restart test for the emitting group. A single site-220
observation on a bounded precursor determines whether the original
triple reaches the next register and lamp with positive polarity. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Send
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1400000

def trial (s : Option Bool) (b : Bool) (w : List Bool) : Row := fun i =>
  if i < -417222 then false
  else if i<0 then build cards (menu s) 0 3 i else row s b w i

def patch (s : Option Bool) (b : Bool) (w : List Bool) :=
  List.ofFn (fun i : Fin (417222+w.length) => run (trial s b w) 417222 (8+↑i.val))

def receive (s : Option Bool) (b : Bool) (w : List Bool) := Remote.rig.row (patch s b w)
def test (s : Option Bool) (b : Bool) (w : List Bool) :=
  run (Remote.trial (patch s b w)) 416878 220

variable (s : Option Bool) (b : Bool) (w : List Bool)

theorem agree (i : Int) (l : -417222≤i) : trial s b w i=row s b w i := by
  rw [trial,if_neg (by omega)]
  split
  · rename_i a
    rw [row,if_pos a]
    exact (pins cards (menu s) 0 3 i (by omega) a).symm
  rfl

theorem raw :
    lights (trial s b w)=[b,b,b] ∧ trial s b w 4=b ∧
    run (trial s b w) 139074 4=s.getD b ∧ run (trial s b w) 278148 4=s.getD b := by
  obtain ⟨out,a,c,d,_⟩ := sends (start s b w)
  have v : lights (trial s b w)=lights (row s b w) := by
    unfold lights
    rw [cone (agree s b w) _ _ (by omega),cone (agree s b w) 8 _ (by omega),
      cone (agree s b w) 69545 _ (by omega)]
  exact ⟨v.trans out,(agree s b w _ (by decide)).trans a,
    (cone (agree s b w) _ _ (by omega)).trans c,(cone (agree s b w) _ _ (by omega)).trans d⟩

theorem blank (t : Nat) :
    ∀i : Int,8+↑w.length+t≤i → run (row s b w) t i=false := by
  induction t with
  | zero =>
    intro i l
    rw [run,row,if_neg (by omega),if_neg (by omega),dif_neg (by omega)]
  | succ t ih =>
    intro i l
    rw [run,step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]
    rfl

theorem restart : receive s b w=run (row s b w) 417222 := by
  funext i
  by_cases l : i<8
  · exact EyeLatch.agreement (Remote.installed (patch s b w))
      (sends (start s b w)).2.2.2.2 i l
  have e := Remote.east (patch s b w) (i-8).toNat
  rw [show (8:Int)+↑(i-8).toNat=i by omega] at e
  rw [receive,e]
  split
  · simp only [patch,List.getElem_ofFn,show (8:Int)+↑(i-8).toNat=i by omega]
    exact cone (agree s b w) _ _ (by omega)
  rename_i g
  rw [patch,List.length_ofFn] at g
  exact (blank s b w _ i (by omega)).symm

theorem returned :
    let x := receive s b w
    run x 416878 220=test s b w ∧
    (∀r,r<3 → run x (length*(3+r)) 4=test s b w) ∧
    run x 486767 (-1)=test s b w := by
  let u := patch s b w
  have ans := Remote.answer u
  have e := (Remote.physical (Remote.rig.row u)).1.symm.trans (Remote.reads u).1
  exact ⟨e,fun r l=>(ans.2.1 r l).1,ans.1⟩

theorem transfer :
    test s b w=b ↔
      let x := receive s b w
      lights (trial s b w)=[b,b,b] ∧
      run x 416878 220=b ∧ (∀r,r<3 → run x (length*(3+r)) 4=b) ∧ run x 486767 (-1)=b := by
  obtain ⟨g,t,u⟩ := returned s b w
  constructor
  · intro e
    exact ⟨(raw s b w).1,g.trans e,fun r l=>(t r l).trans e,u.trans e⟩
  intro a
  exact g.symm.trans a.2.1

end Rule30.Penta.Toll.Swift.Hold.Boot.Send
