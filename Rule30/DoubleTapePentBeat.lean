import Rule30.DoubleTapePentTempoCode

/-!
Follow one physical column through a dense release. The certificate
only supplies a finite lower prefix and checks each 19-cell command
as it is consumed. The right continuation remains arbitrary.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Beat
open Two.Feedback.Control Routing.Op Ruler
set_option Elab.async false

def trail (w i : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (w.testBit i).toNat + 2*trail (E w) (i-1) n

theorem trail_bit (w i : Nat) {n t : Nat} (l : t<n) :
    (trail w i n).testBit t=(evolve w t).testBit (i-t) := by
  induction n generalizing w i t with
  | zero => omega
  | succ n ih =>
    rw [trail]
    cases t with
    | zero =>
      rw [Nat.testBit_zero,evolve,Nat.sub_zero]
      cases w.testBit i <;> simp
    | succ t =>
      rw [Nat.testBit_succ,show ((w.testBit i).toNat+2*trail (E w) (i-1) n)/2=
        trail (E w) (i-1) n by cases w.testBit i <;> simp only [Bool.toNat_true,Bool.toNat_false] <;> omega,
        ih _ _ (by omega),show i-1-t=i-(t+1) by omega,evolve]

def verify (extra tail : Nat) : List Nat → Nat → Bool
  | [],w => (w &&& Rule30.Plan.Packed.ones extra)==tail
  | q::qs,w =>
    ((w >>> (extra+19*qs.length)) &&& 524287 == q) && verify extra tail qs (evolve w 13)

variable {x y z : Row} {w n r : Nat} {qs : List Nat}

private theorem base (p : Packed y (-↑n) w) (a : LeftEq x z)
    (e : verify n r [] w=true) (f : Fits z (-↑n) n r) : Pins x n y := by
  rw [verify,beq_iff_eq] at e
  intro i lo hi
  let k := (i+↑n).toNat
  have g : i= -↑n+↑k := by dsimp [k];omega
  have l : k<n := by dsimp [k];omega
  rw [a i hi,g,f k l,p,←e,Nat.testBit_and,Rule30.Plan.Packed.ones_bit,
    decide_eq_true l,Bool.and_true]

theorem replay (p : Packed y (-↑(n+19*qs.length:Nat)) w) (a : LeftEq x (Dense.load qs z))
    (s : qs.all Dense.safe=true) (e : verify n r qs w=true) (f : Fits z (-↑n) n r) :
    Pins x (n+19*qs.length) y ∧
    ∀ j : Int, -↑(n+19*qs.length:Nat)+↑(13*qs.length:Nat)≤j → j+6*qs.length≤ -13 →
      ∀ t<13*qs.length,run x t j=run y t j := by
  induction qs generalizing x y w with
  | nil =>
    simp only [List.length_nil,Nat.mul_zero,Nat.add_zero] at p ⊢
    exact ⟨base p a e f,by intro j _ _ t ht;omega⟩
  | cons q qs ih =>
    rw [List.all_cons,Bool.and_eq_true] at s
    rw [verify,Bool.and_eq_true,beq_iff_eq] at e
    have safe := Dense.shielded s.1
    obtain ⟨px,h⟩ := readied safe (y:=Dense.load qs z) a
    have py : (Dense.cmd q).Present y := by
      change Rule30.Packet.Has y (-19) 19 q
      intro i hi
      rw [←e.1,Nat.testBit_and,Nat.testBit_shiftRight,
        show (524287:Nat)=Rule30.Plan.Packed.ones 19 by rfl,
        Rule30.Plan.Packed.ones_bit,decide_eq_true hi,Bool.and_true]
      rw [List.length_cons] at p
      rw [show (-19:Int)+↑i= -↑(n+19*(qs.length+1):Nat)+↑(n+19*qs.length+i:Nat) by omega,p]
    have v : Packed ((Dense.cmd q).turn y) (-↑(n+19*qs.length:Nat)) (evolve w 13) := by
      intro i
      have b := p.after 13 i
      rw [List.length_cons,frame] at b
      change run y 13 (-↑(n+19*qs.length:Nat)+↑i+13-19)=_
      rwa [show -↑(n+19*qs.length:Nat)+↑i+13-19= -↑(n+19*(qs.length+1):Nat)+↑i+13 by omega]
    obtain ⟨next,rest⟩ := ih v h s.2 e.2
    have data := Routing.Op.recover safe px py next
    rw [List.length_cons,show n+19*(qs.length+1)=19+(n+19*qs.length) by omega]
    change Pins x (19+(n+19*qs.length)) y at data
    refine ⟨data,?_⟩
    intro j lo hi t lt
    by_cases first : t<13
    · exact light_cone (fun i l r => data i (by omega) (by omega))
    have g := rest (j+6) (by omega) (by omega) (t-13) (by omega)
    have eq (u : Row) : (Dense.cmd q).turn u=shift (run u 13) (-6) := by
      funext i
      change run u 13 (i+13-19)=run u 13 (i+ -6)
      congr 1;omega
    rw [eq,eq,show (j+6:Int)=j-↑(t-13:Nat)+6+↑(t-13:Nat) by omega] at g
    change frame (shift (run x 13) (-6)) (t-13) (j-↑(t-13:Nat)+6)=
      frame (shift (run y 13) (-6)) (t-13) (j-↑(t-13:Nat)+6) at g
    rw [move,move,shift,shift,frame,frame,←run_add,←run_add,
      Nat.add_sub_of_le (by omega),show j-↑(t-13:Nat)+6+ -6+↑(t-13:Nat)=j by omega] at g
    exact g

theorem column (a : LeftEq x (Dense.load qs z)) (s : qs.all Dense.safe=true)
    (e : verify n r qs w=true) (f : Fits z (-↑n) n r) (len : n+6*qs.length=533)
    (space : 6*qs.length≤520) (t : Nat) (l : t<13*qs.length) :
    run x t (-533)=(trail w (13*qs.length) (13*qs.length)).testBit t := by
  let m := n+19*qs.length
  have p := Seal.image.filled m w
  rw [(replay p a s e f).2 _ (by omega) (by omega) t l,trail_bit _ _ l]
  have b := p.after t (13*qs.length-t)
  rw [frame,show -↑m+↑(13*qs.length-t:Nat)+↑t= -533 by unfold m;omega] at b
  exact b

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Beat
