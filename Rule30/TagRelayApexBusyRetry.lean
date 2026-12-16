import Rule30.TagRelayApexBusyPacket
import Rule30.TagRelayApexSirenPhysical
import Rule30.RecurrentWrite

/-! The generated request for another copy. Divert this request after
the miss, retaining all prior samples and the entire western tape. -/
namespace Rule30.TagRelay.Apex.Busy
open HiddenTile HiddenTile.Holly
open HiddenTile.Holly.Home.Sixteen (Nibble Ready phase span code)
open Routing.Op (LeftEq)
open Rule30.Packet (Has)
open Fir (view)
open Recurrent (toggle)
open Plan.Packed (join)
set_option maxRecDepth 32000
set_option maxHeartbeats 1200000

variable {x y : Row} {i j : Nibble} {q : Nat}

theorem received (g : Ready x (step.issue spins y) i) :
    LeftEq (view (run x 16922) 158) (Land.supply (carry spins y)) ∧
    Has (view (run x 16922) 158) 0 38 (message i) := by
  have h := message_at (y:=Land.supply (carry spins y)) g (far spins)
  rwa [show 3522+10*distance spins=16922 by decide,
    show (distance spins:Int)-1182=158 by decide] at h

namespace Retry

set_option maxHeartbeats 120000000 in
private theorem noCopy {x y : Row} (g : LeftEq x (Land.supply y))
    (h : Has x 0 38 (message closed ^^^ (1 <<< 5))) :
    Ready (view (run x 260) (-109)) y 11 := by
  refine Direct.transmit (t:=260) (w:=369) (z:=Land.patch) (c:=Land.edges)
    (width:=38) (input:=message closed ^^^ (1 <<< 5)) (extent:=span 11)
    (output:=code 11) (cert:=0x80c080c0408080c008c8c088c8c08088c2acaeacaeacaeacad00224022200242220a282a0862280808618bab8aab8bab8aaa79a5b825b9a5b8258898b9089898b9089989c908898948088914f474f474f474f46a091a110908129108098390c3898390c3951c958819148488100e2e4b2e0e2e4b2e5470563264501232473ebf2abf3ebf2ab9e7d7e5d7e7d7e5d73ef2feb2fef2feb2e7cfcfcfcfcfcfcfcd80030003000200030880188018801880150008000800000000002100200021000000020042000200420040404048004040481898908888909088829a9a9a9a9a9a9a99020110010102100100809180101081001032123012321030020c6c4c6c4c6c4c6c54140424001404240065446144654461442060c030c060c030c54105600441012004120a920a920a920a9e5c2a542e5c2a54220a280b2a0a280b2a54101612241012120736a722a736a722a1675765566757655620f0e4b0e0f0e4b0e747054306450143042b8bab8bab8bab8bac8c848888848488814d4d4d4d4d4d4d4c999189109981091081d9d9d9d9d9d9d9da80c080c4408080c418d8d088c8d09088c29e9e9e9e9e9e9e9d732352213302522103b3f3b3f3b3f3b3f54185498cc101098c39b5e915f9b5e915cf2ead2aaf2ead2aa9e5d4e5d4e5d4e5d422e2c4b2c2e2c4b2c5452561244521212472eaf2eaf2eaf2ea9f7d6a5d6f7d6a5d62babababababababac090811090800110801819081818190819018108818100088100606420606064206606040206040002040181818181818181a8080c0008080c000204200020042000204800480008004800080c0008000c0008010800080000001800020102010201000102204220422042204100020002000200400008000804080008008c8008808c00088008c888c888c888c89002000202040002000402000202000002000020002021000020200400040400000400048000808400008090108010100080100212021202120212800020000000200104000000200000002080048000008400000080809080008010012321222021212200125312531253125322200240062002400026204220262042204042420200420202050c0d0c050c0d0c01119001901190019021010301000103010262206222602062205d5d5d5d5d5d5d5d204060486020400860839291130290910201e1c961c1e1c961cece0ac60cca02c60877377737773777374819091910090919028b1a93198a1293187bebfaebfbebfaeb9ffffffffffffffff80408000804080008224022402240224010042000200400000004800480000004000009000900090001000300230201002300332112213300122103333333333333333481808181008081801191811191810111855d5d5d5d5d5d5d5ac6c684464684844615f5f5f5f5f5f5f5eb99129111981291105ddb5ddb5ddb5ddb222c424c4628404c00cf24cb24cf24cb2445c5496045c54960488e48c6448a40460063d321d263d321d22232a430a232a430a767216222452162001bcf1bcf1bcf1bcf200822082028020861a282a0832280a08215c555c555c555c5544640444402404440a68aa68aa68aa68a4000c00040408400c0440460064400200411889088918890889a181a180a181a18022320032023200320460206020602060205c1c5c1c5c1c5c1c204040484000404840819081110090911028a1a92188a12121872eaf2eaf2eaf2ea9f7d6a5d6f7d6a5d62babababababababad19081109180011081191919191919191a80408040408080400080c000c0408000c226242206242022041595959595959595a80c080444080804410d0d080c0d09080c2b496b496b496b4954242520202425200034a434a434a434a440000490004004800045004020450040204a884a884a884a88200840080008420800a080b0802080908009051905090519050b3a112a133a112a1105050585050505853a180a18120808180118591859185918592404240404042004080a480a480a480a4408084800040800000042020200420600008c010c008c010c0119081800110818000323032303230323080200021002000210622042202200422002226222622262226408044804000008040002400240020402448408840c8000040802130213021302134808090010080000000810101008109000084010c0084010c01080810000108100001010300002103000064206020642060205c9c5c9c5c9c5c9c200840484008404840818091910080919039b1a91199a1291185fdfdfdfdfdfdfdfae6c6a4c66684a4c61ffffffffffffffff010081008100010081010901090109010a8000004080000040084008400840084008010000000120000004000420000000200404840080048400000108090801080908003012322010023204121522321005221013972107139721072831291130210b10204e1c861c4e1c861ca8e4ac40c8a42c40817172597171725972a392b1932290919239f5f975f9f5f975cfbebfaebfbebfaeb9ffffffffffffffff68c8c088c8c08088c2acaeacaeacaeacad62624222224242220a6a6a6a6a6a6a6a644c0c480444084804064646464646464654040004200400042080440440408004400080c4104040840040210460040520600404048c24808408248d9895889990858810777e777e777e777ea8b0a93198a02131873ebf2abf3ebf2ab9e7d7e5d7e7d7e5d73efafebafefafebae7fffffffffffffffd830302030102020308909890989098909400090008000900082020202100202021062624222224242220ae2eae2eae2eae2e4c8884888c80848882eaeaeaeaeaeaeae902030243010200430c9c948898948488104f4e4f4e4f4e4f4ea090a910908029108098b9083898b9083941894889810848810070e430e070e430e767056206650162041b9b9b9b9b9b9b9ba40c048c8804008c81048d488c8409488404e5c861c4e5c861ca8c4ac44c8842c40813972197139721973b392b1133290b1122fefefefefefefefd73635263334252630) ⟨g,h⟩ ?_ ?_ <;> decide +kernel

def edit (x : Row) (q : Nat) := toggle (run x 16922) (158+↑q)

theorem single (x : Row) (q : Nat) (s : Int) :
    edit x q s≠run x 16922 s ↔ s=158+↑q := Recurrent.toggle_one _ _ _

/-- Only a local certificate for the altered message is needed. All
the forwarding before and after it is independent of the bit chosen. -/
theorem forward (g : Ready x (step.issue spins y) i)
    (h : ∀{z w : Row}, LeftEq z (Land.supply w) →
      Has z 0 38 (message i ^^^ (1 <<< q)) →
        Ready (view (run z 260) (-109)) w j) :
    Ready (run (edit x q) 372) y (phase j spins) := by
  have r := received g
  have a : LeftEq (view (edit x q) 158) (Land.supply (carry spins y)) := by
    intro s l
    rw [view,edit,toggle,if_neg (by omega)]
    exact r.1 s l
  have e : toggle (view (run x 16922) 158) (0+↑q)=view (edit x q) 158 := by
    funext s
    simp [toggle,view,edit]
  have b := Recurrent.changed r.2 q
  rw [e] at b
  have c := Home.Sixteen.Ready.after (k:=spins) (y:=y) (h a b)
  have f : Home.Sixteen.orbit (view (run (view (edit x q) 158) 260) (-109)) spins=
      run (edit x q) 372 := by
    funext s
    rw [Home.Sixteen.orbit,Fir.view_run,Fir.view_run,Fir.view_run,←run_add,
      view,view,view,spins]
    congr 1 <;> omega
  rwa [f] at c


def erase (x : Row) := edit (run x (visit*3)) 5
def resume (x : Row) := run (erase x) 372

theorem source (g : Prepared x Busy.start) :
    run x 68804 163=true ∧
    (∀j,erase x j≠run x 68804 j ↔ j=163) ∧
    Prepared (run x 69176) 5 ∧ Prepared (resume x) ordinary := by
  have p : Prepared (run x (visit*3)) closed := by simpa only [missed] using ready g 3
  have r := launch p
  have a : run (run x (visit*3)) 16922=run x 68804 := (run_add x (visit*3) 16922).symm
  have b := (received r).2 5 (by decide)
  rw [view,a,show (158:Int)+(0+↑(5:Nat))=163 by decide] at b
  have h : Prepared (run x (visit*4)) 5 := by simpa only [entered] using ready g 4
  refine ⟨b.symm.trans (by decide +kernel),?_,h,?_⟩
  · intro j
    rw [erase,edit,a]
    exact Recurrent.toggle_one _ _ _
  exact forward (q:=5) (j:=11) r noCopy

theorem refuses (g : Prepared x Busy.start) (dense : Bool) (t : Nat) :
    ¬Beacon.found false dense (resume x) t := rejects (source g).2.2.2 (by decide) dense t

def trial (x : Row) (t : Nat) := if t<68804 then run x t else run (erase x) (t-68804)



theorem tail (x : Row) (t : Nat) : trial x (69176+t)=run (resume x) t := by
  rw [trial,if_neg (by omega),resume,←run_add,show 69176+t-68804=372+t by omega]

theorem near (g : Prepared x start) (t : Nat) (l : t≤69198) :
    trial x t sensor=run x t sensor := by
  rw [trial]
  split
  · rfl
  rename_i b
  have e : run x t=run (run x 68804) (t-68804) := by
    rw [←run_add,show 68804+(t-68804)=t by omega]
  rw [e]
  apply light_cone
  intro j _ r
  apply Classical.byContradiction
  intro ne
  have u := ((source g).2.1 j).mp ne
  unfold sensor at r
  omega

theorem denied (g : Prepared x start) (dense : Bool) (t : Nat) :
    ¬Siren.Drop.test dense (trial x) t := by
  intro h
  by_cases p : 69176≤t
  · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le p
    apply refuses g dense u
    intro j l a
    have b := h _ l a
    rwa [Nat.add_assoc,tail] at b
  by_cases d : t≤65913
  · have a : Beacon.found false dense x t := by
      intro j l r
      change j<3286 at l
      rw [←near g _ (by omega)]
      exact h j l r
    obtain ⟨n,b,e⟩ := (sends g dense t).mp a
    unfold visit at b
    omega
  obtain ⟨j,a,b,c⟩ := Beacon.cover false (69176-t) (by omega) (by change _≤3263;omega)
  have m := Beacon.high false j a
  have u := (h j m.1 (Or.inr (Or.inr a))).trans m.2
  have y := (source g).2.2.2
  have z := (Beacon.frame y regular 0).blank
  rw [Stream.clock,run] at z
  rw [show t+j=69176+(t+j-69176) by omega,tail,z _ (by omega) (by omega)] at u
  contradiction

/-- The two runs differ first at the generated retry. The
edited trajectory has no detector match from tick zero. -/
theorem veto (g : Prepared x start) (dense : Bool) :
    (∀t<68804,trial x t=run x t) ∧
    (∀j,trial x 68804 j≠run x 68804 j ↔ j=163) ∧
    Prepared (run x 69176) 5 ∧ Prepared (trial x 69176) ordinary ∧
    (∀t,¬Siren.Drop.test dense (trial x) t) ∧
    (∀n,Beacon.found false dense x (visit*(4+n)+2109)) := by
  have a := source g
  refine ⟨fun t l => if_pos l,?_,a.2.2.1,?_,denied g dense,?_⟩
  · have r : trial x 68804=erase x := by rw [trial,if_neg (by omega),Nat.sub_self,run]
    rw [r]
    exact a.2.1
  · have r := tail x 0
    rw [run] at r
    rw [r]
    exact a.2.2.2
  intro n
  exact (sends g dense _).mpr ⟨4+n,rfl,by omega⟩

end Retry

end Rule30.TagRelay.Apex.Busy
