import Rule30.PacketTargetLoad

/-!
The stored bit, its nonlinear write and the next gate operand on the
same physical orbit. A stage lasts 330 ticks and moves 152 sites left.
-/
namespace Rule30.Diagonal.Packets

private theorem relabel {r : Row} {t u : Nat} {i j : Int} {x : Bool}
    (h : run r t i = x) (e : t=u) (f : i=j) : run r u j = x := by
  subst u j;exact h

private theorem rename_output {r : Row} {t u s k : Nat} {i j a b : Int} {x : Bool}
    (h : run (Forward.put (run r t) i x) s a = x)
    (e : t=u) (f : i=j) (g : s=k) (d : a=b) :
    run (Forward.put (run r u) j x) k b = x := by
  subst u j k b;exact h

theorem stage_orbit (x : Bool) (ys xs : Records) (b d : Bool) (w : Stream) :
    let r := installRow x (ys++(b,d)::xs) w
    let t := 2+330*ys.length
    let j := -2-152*(ys.length:Int)
    let p := fold ys x
    run r t j = p ∧
    run r (t+70) (j-71) = !b ∧
    run r (t+228) (j-228) = d ∧
    run r (t+311) (j-145) = d ∧
    run r (t+312) (j-144) = result p b d ∧
    run r (t+330) (j-152) = result p b d := by
  let r := installRow x (ys++(b,d)::xs) w
  have g : Blank r := (installed _ _ _).1
  have h := stageAt x ys xs b d w
  have a := congrArg Prod.snd h.sites.1
  have c := h.sites.2.1
  have e := h.sites.2.2.1
  have p := congrArg Prod.snd (Stage.pre g h).ready
  have q := congrArg Prod.snd (Stage.post g h).here
  have z := congrArg Prod.snd (Stage.send g h).read
  rw [raised_bit] at q
  simp only [Sweep.physical] at a c e p q z
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact relabel a (by omega) (by omega)
  · exact relabel c (by omega) (by omega)
  · exact relabel e (by omega) (by omega)
  · exact relabel p (by omega) (by omega)
  · exact relabel q (by omega) (by omega)
  · exact relabel z (by omega) (by omega)

theorem initial_replacement (x : Bool) (ys xs : Records) (b d z : Bool) (w : Stream) :
    let r := installRow x (ys++(b,d)::xs) w
    let q := installRow x (ys++(b,z)::xs) w
    let t := 2+330*ys.length
    let j := -2-152*(ys.length:Int)
    run q (t+311) = Forward.put (run r (t+311)) (j-145) z := by
  have a := one_site x ys xs b d z w
  dsimp only at a ⊢
  rw [show 89*ys.length+83+(2+241*ys.length+228)=2+330*ys.length+311 by omega,
      show (↑(89*ys.length+83:Nat):Int)-↑(2+241*ys.length+228:Nat)=
        -2-152*(ys.length:Int)-145 by omega] at a
  exact a

theorem result_replacement (x : Bool) (ys xs : Records) (b d z : Bool) (w : Stream) :
    let r := installRow x (ys++(b,d)::xs) w
    let t := 2+330*ys.length
    let j := -2-152*(ys.length:Int)
    let v := Forward.put (run r (t+312)) (j-144) z
    run v 18 (j-152) = z := by
  let r := installRow x (ys++(b,d)::xs) w
  let s := 89*ys.length
  let m := 2+241*ys.length+228
  let p := ((raised (fold ys x) b d).1,z)
  have e := Stage.after (installed _ _ _).1 (stageAt x ys xs b d w) z
  have a := congrArg Prod.snd e.2.read
  have o : Sweep.plant r (s+84) m p =
      Forward.put (run r (s+84+m)) (↑(s+84:Nat)-↑m) z := e.1
  change (Sweep.branch r (s+84) m p (s+89) (m+13)).2 = z at a
  rw [Sweep.later _ _ _ _ _ _ (by omega),o] at a
  dsimp only at a ⊢
  unfold s m r at a
  exact rename_output a (by omega) (by omega) (by omega) (by omega)

end Rule30.Diagonal.Packets
