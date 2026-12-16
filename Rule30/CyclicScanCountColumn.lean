import Rule30.CyclicScanColumnDate

/-! Lift the seven-sample detector to the entire strict population family. An arm at the cutoff is unnecessary, even when the threshold varies. -/
namespace Rule30.CyclicScan.Count
open HiddenTile HiddenTile.Pace HiddenTile.Pace.Piece
open Ruler (frame)
set_option Elab.async false

open Column (ending rejection phaseRewind seen exclude arrivalBits firstAt coordinate crossing)

variable {w : List Bool} {r t : Nat}

theorem endSite (h : r≤w.count true) (l : Balance.time r w.length≤t+18) :
    run (Balance.board r w) t (-13)=ending (Balance.time r w.length-t) := by
  let d := Balance.time r w.length
  let u := d-t
  by_cases f : d≤t
  · have g := Balance.stripe h (t-Balance.time r w.length) (-13) (by decide)
    rw [Nat.add_sub_of_le f] at g
    rw [g,ending,if_pos (Nat.sub_eq_zero_of_le f)];rfl
  have b : t<Balance.time r w.length := Nat.lt_of_not_ge f
  have m : t%17=(34-u)%17 := by unfold u d Balance.time at *;omega
  change _=ending u
  rw [ending,if_neg (by unfold u;omega)]
  by_cases y : u<13
  · have a := Balance.trace h t u (by unfold u d;omega) (12-u)
    rw [frame,Balance.port,show -↑(Balance.time r w.length)-↑(12-u:Nat)-1+↑t= -13 by unfold u d at *;omega,
      phaseRewind t ((34-u)%17) u (by omega)] at a
    rw [if_pos y,a]
  have a := Balance.lower h b (u-13) (by unfold u d;omega)
  rw [frame,Balance.port,show -↑(Balance.time r w.length)+↑(u-13:Nat)+↑t= -13 by unfold u d at *;omega,
    show ↑(u-13:Nat)-2=(u:Int)-15 by omega] at a
  rw [if_neg y,a]
  simp only [lane,clock,Nat.mod_mod,m]

theorem silent (h : r≤w.count true) (t : Nat) : ¬seen (Balance.board r w) t := by
  intro q
  by_cases l : Balance.time r w.length≤t+18
  · apply rejection ⟨Balance.time r w.length-t,by omega⟩
    intro k
    rw [show Balance.time r w.length-t-k.val=Balance.time r w.length-(t+k.val) by omega,
      ←endSite h (by omega)]
    exact q k
  obtain ⟨j,p,r,c,e,f,_⟩ := Balance.slice h (show t<Balance.time r w.length by omega)
  apply exclude c (-19-↑t) (by
    rw [width_append,show width Balance.tail=234 by decide]
    unfold Balance.port at e;omega) (by omega)
  intro k
  have a := k.isLt
  rw [←Ruler.add,←Balance.upper _ _ _ _ (by unfold Balance.port;omega),frame,
    show -19-↑t+6-↑k.val+↑(t+k.val)=(-13:Int) by omega]
  exact q k

theorem extra (n : Nat) : ∃ bs, Balance.blanks n++Balance.tail=middle::bs := by
  cases n with
  | zero => exact ⟨[middle,middle],rfl⟩
  | succ n => exact ⟨Balance.blanks n++Balance.tail,by
      simp only [Balance.blanks,List.replicate_succ,List.cons_append]⟩

theorem pulse (h : w.count true<r) :
    seen (Balance.board r w) (Balance.arrival w+42) := by
  have e := Balance.installed r w
  obtain ⟨bs,z⟩ := extra (17*r-17*(w.count true+1))
  rw [Balance.covered h,z] at e
  have g := e.travel
  have f := Balance.shape w (17*(w.count true+1))
  rw [f.1,f.2.1,show 68+(7140*w.length+170*w.count true+68*(17*(w.count true+1)))=
    Balance.arrival w by unfold Balance.arrival;omega,
    show Balance.launch r w.length-↑(8280*w.length+78*(17*(w.count true+1)))=
      -12-↑(Balance.arrival w) by
        unfold Balance.arrival Balance.launch Balance.port Balance.time;omega] at g
  intro k
  have l := k.isLt
  have p := Balance.common (show 42+k.val<68 by omega)
    (g.strip (42+k.val) (by change _≤68;omega)).2
  have b := p (77-(42+k.val)) (by omega)
  rw [←Ruler.add,←Balance.upper r _ _ _ (by
    change Balance.port r w.length≤ -12-↑(Balance.arrival w)-78+_
    unfold Balance.port Balance.time Balance.arrival;omega),frame,
    show -12-↑(Balance.arrival w)-↑(span middle)+↑(77-(42+k.val))+
      ↑(Balance.arrival w+(42+k.val))=(-13:Int) by
        rw [show span middle=78 by rfl];omega,arrivalBits k] at b
  rw [Nat.add_assoc]
  exact b

theorem earliest (h : w.count true<r) :
    firstAt (Balance.board r w) (Balance.arrival w+42) := by
  refine ⟨pulse h,?_⟩
  intro t l bad
  have p : seen (Balance.raw r w) t := by
    rw [coordinate]
    intro k
    have z := k.isLt
    rw [←Ruler.add,←Balance.upper _ _ _ _ (by
      unfold Balance.port Balance.time Balance.arrival at *;omega),
      frame,show -19-↑t+6-↑k.val+↑(t+k.val)=(-13:Int) by omega]
    exact bad k
  let m := 17*(w.count true+1)
  have full := Balance.installed r w
  have seq : Balance.pieces r w=Balance.payload w++(Balance.blanks m++
      (Balance.blanks (17*r-m)++Balance.tail)) := by
    rw [Balance.covered h,Balance.part,List.append_assoc]
  rw [seq] at full
  have cost : ticks (Balance.payload w)=7140*w.length+170*w.count true := by
    rw [Balance.payload,duration,(Balance.ten_size _).1,(Balance.ten_size _).2];omega
  have dist : Balance.launch r w.length-↑(Pace.width (Balance.payload w))+
      ↑(68+ticks (Balance.payload w))= -12+10*↑m := by
    rw [cost,(Balance.spanOf _).1];unfold Balance.launch Balance.port Balance.time m;omega
  by_cases a : t<68+ticks (Balance.payload w)
  · obtain ⟨j,q,u,c,g,b,_⟩ := full.slice t a
    apply exclude c (-19-↑t) _ _ ((coordinate _ _).mp p)
    · rw [width_append,width_append,(Balance.plain _).1];omega
    unfold m at *;omega
  obtain ⟨bs,e⟩ := extra (17*r-m)
  rw [e] at full
  exact crossing full.travel dist (by omega) (by unfold m Balance.arrival at *;omega) p

theorem vertical (r : Nat) (w : List Bool) (t : Nat) :
    Column.firstAt ((Balance.code r).row w) (t+42) ↔
    Balance.firstAt ((Balance.code r).row w) t := by
  rw [Balance.reading,Balance.encoded]
  constructor
  · rintro ⟨p,q⟩
    have h : w.count true<r := Nat.lt_of_not_le fun y => silent y _ p
    have a := earliest h
    have x : t+42=Balance.arrival w+42 :=
      Nat.le_antisymm (Nat.le_of_not_gt fun l => q _ l a.1)
        (Nat.le_of_not_gt fun l => a.2 _ l p)
    exact ⟨h,by omega⟩
  rintro ⟨h,rfl⟩
  exact earliest h

end Rule30.CyclicScan.Count
