import Rule30.PortRemoteCone
import Rule30.WatchHeadMuxRun
import Rule30.Cascade
import Rule30.RayPeriod

/-!
A second layout puts the address from a remote selection directly
against an arbitrary finite list of two-record writes. The program
prefix is prepared once for the list, independently of the four
literal input bits. The large delay restores the whole prefix.
-/
namespace Rule30.PortWrite.Remote.Relay
open Packet Routing PhaseReader PhaseReader.Memory.Route Strip
open HeadMux (Card)
open Plan.Packed (join)

/-- Seven consecutive PORT_WRITE instructions. Site 0 is the first operand. -/
def lead : Op := ⟨98,112,0xaa5d9a4ceb7522d18701be34f047,0⟩

def cuts (k : Nat) :=
  List.replicate 8 true ++ [false,false] ++
  (List.replicate k [true,true,true,true,false,false]).flatten ++
  [true,true,true,true,true,false]

theorem protected_lead : Protected lead :=
  protects (bs:=cuts 4) (by decide) (by decide +kernel)

/-- At the delivery tick the result has a zero immediately on its left,
then the finite program for the next writes. -/
def target (ds : List Card) : Row :=
  fun i => if i = -1 then false else HeadMux.tape ds (i+1)

def width (ds : List Card) := 1+24*ds.length
def span (ds : List Card) := 124+width ds
def delay (ds : List Card) := 2^(69+13*ds.length)
def program (ds : List Card) := lead.fill (target ds) (width ds)
def header (a b : Bool) := 0xc3e + a.toNat + 256*b.toNat
def packet (c d : Bool) := 0x108 + 2*c.toNat + 4*d.toNat
def result (a b c d : Bool) := !(if address a b then d else c)

def near (ds : List Card) (a b : Bool) : Row := fun i =>
  if i < -(112+(width ds:Int)) then false
  else if i<0 then program ds i else (header a b).testBit i.toNat

def initial (ds : List Card) (a b c d : Bool) : Row := fun i =>
  if i<2*(delay ds:Int)+12 then near ds a b i
  else (packet c d).testBit (i-(2*(delay ds:Int)+12)).toNat

/-- Move left by the delay so that every list delivers to site −14. -/
def seed (ds : List Card) (a b c d : Bool) :=
  atSite (initial ds a b c d) (delay ds)

def arrival (ds : List Card) (a b c d : Bool) :=
  run (seed ds a b c d) (delay ds)

def board (ds : List Card) (a b c d : Bool) :=
  atSite (run (seed ds a b c d) (delay ds+98)) (-15)

variable (ds : List Card) (a b c d : Bool)

theorem delay_value : delay ds = 2^(69+13*ds.length) := rfl

theorem long : 128 ≤ delay ds := by
  rw [delay_value]
  exact Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) (by omega : 7≤69+13*ds.length)

private theorem ticks : ∃ k, delay ds = 128+8*k := by
  have h : 8 ∣ delay ds := by
    rw [delay_value,show 69+13*ds.length=3+(66+13*ds.length) by omega, Nat.pow_add]
    exact Nat.dvd_mul_right _ _
  have l := long ds
  exact ⟨(delay ds-128)/8,by omega⟩

theorem clear (i : Int) (hi : 11<i) : near ds a b i=false := by
  rw [near,if_neg (by omega),if_neg (by omega)]
  have bound : header a b < 2^12 := by cases a <;> cases b <;> decide
  exact Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le bound (Nat.pow_le_pow_right (by decide) (by omega)))

theorem blank :
    (∀ i : Int, i < -(delay ds:Int)-112-width ds → seed ds a b c d i=false) ∧
    (∀ i : Int, (delay ds:Int)+20<i → seed ds a b c d i=false) := by
  constructor
  · intro i hi
    rw [seed,atSite,initial,if_pos (by omega),near,if_pos (by omega)]
  intro i hi
  rw [seed,atSite,initial,if_neg (by omega)]
  have bound : packet c d < 2^9 := by cases c <;> cases d <;> decide
  exact Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le bound (Nat.pow_le_pow_right (by decide) (by omega)))

/-- A common right-frame period for both the untouched and the edited
near words. The 125+24m required sites fit in 63+12m pairs. -/
theorem return_delay {x : Row} {p : Int} (e : ∀ j≥p, x j=false)
    (i : Int) (lo : p-↑(span ds)≤i) :
    run x (delay ds) (delay ds+i)=x i := by
  have small (m : Nat) : 63+12*m<2^(6+m) := by
    induction m with
    | zero => decide
    | succ m ih => rw [← Nat.add_assoc,Nat.pow_succ];omega
  have h := RayPeriod.blank e _ _ (small ds.length) 0 i (by unfold span width at lo;omega)
  rw [Ruler.origin,Ruler.frame,Nat.zero_add,
    show 6+ds.length+(63+12*ds.length)=69+13*ds.length by omega,Int.add_comm] at h
  exact h

theorem returns (i : Int) (lo : -(112+(width ds:Int))≤i) (hi : i<12) :
    arrival ds a b c d i = near ds a b i := by
  rw [arrival,seed,PhaseReader.shift]
  have h : run (initial ds a b c d) (delay ds) (delay ds+i) =
      run (near ds a b) (delay ds) (delay ds+i) := by
    apply light_cone
    intro j _ upper
    exact if_pos (by omega)
  rw [h]
  exact return_delay ds (p:=12) (fun j hj => clear ds a b j (by omega)) i
    (by unfold span;omega)

theorem command :
    lead.Present (arrival ds a b c d) ∧
    Op.Pins (lead.turn (arrival ds a b c d)) (width ds) (target ds) := by
  apply Strip.advance protected_lead
  intro i lo hi
  change -↑(112+width ds:Nat)≤i at lo
  rw [returns ds a b c d i (by omega) (by omega),near,if_neg (by omega),
      if_pos hi,program]

private theorem incoming :
    Wave.Front 73 (initial ds a b c d) (2*(delay ds:Int)+12)
      (delay ds) (packet c d) := by
  constructor
  · intro i lo hi
    rw [initial,if_pos hi,clear ds a b i (by omega)]
  intro i hi
  rw [initial,if_neg (by omega),show
      (2*(delay ds:Int)+12+↑i-(2*(delay ds:Int)+12)).toNat=i by omega]

private theorem loop (c d : Bool) :
    Wave.incoming 73 (packet c d) 136 = Wave.incoming 73 (packet c d) 128 := by
  cases c <;> cases d <;> decide +kernel

theorem delivered :
    Has (arrival ds a b c d) 12 73 (Wave.incoming 73 (packet c d) 128) := by
  have eq : Wave.incoming 73 (packet c d) (delay ds) =
      Wave.incoming 73 (packet c d) 128 := by
    obtain ⟨k,hk⟩ := ticks ds
    rw [hk]
    clear hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Nat.mul_succ,← Nat.add_assoc,Wave.incoming_add,ih,← Wave.incoming_add]
      exact loop c d
  have h := ((incoming ds a b c d).after (delay ds) (by omega)).word
  rw [eq] at h
  intro i hi
  rw [arrival,seed,PhaseReader.shift,h i hi]
  congr 1
  omega

def collision (a b c d : Bool) := join 1 112 lead.bits
  (join 1 12 (header a b) (Wave.incoming 73 (packet c d) 128))

theorem meets : Has (arrival ds a b c d) (-112) 197 (collision a b c d) := by
  have h : Has (arrival ds a b c d) 0 12 (header a b) := by
    intro i hi
    rw [returns ds a b c d _ (by omega) (by omega),near,
        if_neg (by omega),if_neg (by omega),Int.zero_add,show ((i: Int)).toNat=i by omega]
  have p : Has (arrival ds a b c d) (-112) 112 lead.bits :=
    (command ds a b c d).1
  exact p.append (h.append (delivered ds a b c d))

set_option maxRecDepth 5000 in
private theorem table (a b c d : Bool) :
    let x := collision a b c d
    (evolve x 14).testBit 96=address a b ∧
    (evolve x 98).testBit 0=result a b c d := by
  decide +revert +kernel

theorem selected :
    run (arrival ds a b c d) 14 (-2) = address a b ∧
    board ds a b c d 1=result a b c d := by
  have e := (meets ds a b c d).after (m:=1) 98 (by decide) 0 (by decide)
  have f := (meets ds a b c d).after (m:=97) 14 (by decide) 96 (by decide)
  rw [board,atSite,run_add]
  exact ⟨f.symm.trans (table a b c d).1,e.symm.trans (table a b c d).2⟩

theorem prepared :
    board ds a b c d 0=false ∧
    Op.Pins (board ds a b c d) (24*ds.length) (HeadMux.tape ds) := by
  have use (i : Int) (lo : -↑(width ds)≤i) (hi : i<0) :
      board ds a b c d (i+1)=target ds i := by
    have e := (command ds a b c d).2 i lo hi
    rw [board,atSite,run_add]
    change run (arrival ds a b c d) 98 (-15+(i+1))=_
    rw [show -15+(i+1)=i+↑lead.ticks-↑lead.width by unfold lead;dsimp;omega]
    exact e
  constructor
  · have u := use (-1) (by unfold width;omega) (by omega)
    rwa [target,if_pos rfl,show (-1:Int)+1=0 by decide] at u
  intro i lo hi
  have eq := use (i-1) (by unfold width;omega) (by omega)
  rwa [target,if_neg (by omega),Int.sub_add_cancel] at eq


theorem literals :
    let x := seed ds a b c d
    let n : Int := delay ds
    x (-n)=a ∧ x (8-n)=b ∧ x (n+13)=c ∧ x (n+14)=d := by
  dsimp only [seed,atSite]
  rw [show (delay ds:Int)+(-(delay ds:Int))=0 by omega,show (delay ds:Int)+(8-delay ds)=8 by omega,
      initial,if_pos (by omega),near,if_neg (by omega),if_neg (by omega),
      initial,if_pos (by omega),near,if_neg (by omega),if_neg (by omega),
      initial,if_neg (by omega),initial,if_neg (by omega),
      show ((delay ds:Int)+(delay ds+13)-(2*delay ds+12)).toNat=1 by omega,
      show ((delay ds:Int)+(delay ds+14)-(2*delay ds+12)).toNat=2 by omega]
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- The controller and every other seed cell are independent of the inputs. -/
theorem independent (i : Int) (ha : i≠-(delay ds:Int)) (hb : i≠8-delay ds)
    (hc : i≠delay ds+13) (hd : i≠delay ds+14) :
    seed ds a b c d i=seed ds false false false false i := by
  simp only [seed,atSite,initial,near]
  split
  · split
    · rfl
    split
    · rfl
    by_cases small : (delay ds+i).toNat<12
    · have eq (u v : Bool) (j : Fin 12) (l : j.val≠0) (r : j.val≠8) :
          (header u v).testBit j.val=(header false false).testBit j.val := by
        decide +revert +kernel
      exact eq a b ⟨_,small⟩ (by dsimp;omega) (by dsimp;omega)
    have z (u v : Bool) : (header u v).testBit (delay ds+i).toNat=false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
        (by cases u <;> cases v <;> decide : header u v<2^12)
        (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [z,z]
  let j := ((delay ds:Int)+i-(2*delay ds+12)).toNat
  by_cases small : j<9
  · have eq (u v : Bool) (k : Fin 9) (l : k.val≠1) (r : k.val≠2) :
        (packet u v).testBit k.val=(packet false false).testBit k.val := by
      decide +revert +kernel
    exact eq c d ⟨_,small⟩ (by dsimp [j];omega) (by dsimp [j];omega)
  have z (u v : Bool) : (packet u v).testBit j=false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
      (by cases u <;> cases v <;> decide : packet u v<2^9)
      (Nat.pow_le_pow_right (by decide) (by omega)))
  exact (z c d).trans (z false false).symm

theorem early : run (seed ds a b c d) 14 (-↑(delay ds)-2)=address a b := by
  have big := long ds
  rw [seed,PhaseReader.shift,show (delay ds:Int)+(-(delay ds:Int)-2) = -2 by omega]
  refine Eq.trans ?_ (selected ds a b c d).1
  apply light_cone
  intro j lo hi
  rw [initial,if_pos (by omega)]
  by_cases s : j<12
  · exact (returns ds a b c d j (by omega) s).symm
  have h : j=12 := by omega
  subst j
  rw [clear ds a b 12 (by decide)]
  have z := delivered ds a b c d 0 (by decide)
  rw [Wave.incoming_head _ _ (by decide)] at z
  have v : (packet c d).testBit 0=false := by cases c <;> cases d <;> decide
  rw [v,Int.natCast_zero,Int.add_zero] at z
  exact z

/-- The first pulse reaches the fixed output site exactly 123 ticks
before the answer, independently of all inputs and program contents. -/
theorem trigger :
    (∀ t<delay ds-25, run (seed ds a b c d) t (-14)=false) ∧
    run (seed ds a b c d) (delay ds-25) (-14)=true := by
  have l := long ds
  constructor
  · intro t ht
    rw [seed,PhaseReader.shift]
    exact ((incoming ds a b c d).after t (by omega)).gap _ (by omega) (by omega)
  have e (t : Nat) : Cascade.frame (near ds a b) 11 t 0=true := by
    induction t with
    | zero =>
      simp only [Cascade.frame,run,Int.natCast_zero,Int.add_zero,Int.sub_zero]
      rw [near,if_neg (by omega),if_neg (by omega)]
      cases a <;> cases b <;> decide
    | succ t ih =>
      rw [Cascade.update,ih,Cascade.ahead _ _ (clear ds a b) _ _ (by decide),
          Cascade.ahead _ _ (clear ds a b) _ _ (by decide)]
      rfl
  rw [seed,PhaseReader.shift,show (delay ds:Int)+(-14)=11+↑(delay ds-25:Nat)-0 by omega]
  refine Eq.trans ?_ (e (delay ds-25))
  apply light_cone
  intro j _ hi
  exact if_pos (by omega)

/-- The two selections and the return expressed entirely in physical sites. -/
theorem output :
    let x := seed ds a b c d
    let n := delay ds
    let w := run x 14 (-↑n-2)
    w = !(x (-↑n) && x (8-n)) ∧ run x (n+14) (-2) = w ∧
    run x (n+98) (-14) = !(if w then x (n+14) else x (n+13)) := by
  obtain ⟨l,r,u,v⟩ := literals ds a b c d
  obtain ⟨f,g⟩ := selected ds a b c d
  dsimp only
  rw [l,r,u,v,early,run_add]
  exact ⟨rfl,f,g⟩

end Rule30.PortWrite.Remote.Relay
